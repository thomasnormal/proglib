import LeanModels.Refine.RvfiPlatform

/-! Image-driven RVFI replay.  This is the ISA-side obligation retained after
removing the uninstantiated loaded-core wrapper.  It checks every retirement
class through the same cross-row, profile-parameterized boundary as the public
receipt, with the instruction image supplied by the linked bytes. -/

open LeanModels.Rv LeanModels.Refine LeanModels.Refine.RvfiPorts
open LeanModels.Sv LeanModels.Sv.Observe

namespace PicoRvfiImageReplay

structure Counts where
  retired : Nat := 0
  addi : Nat := 0
  traps : Nat := 0
  counters : Nat := 0
  memory : Nat := 0
  other : Nat := 0
  deriving Repr

def parseFields (fields : List String) : IO PortSample := do
  let vals ← fields.drop 1 |>.mapM fun field => do
    let [name, bits] := field.splitOn "="
      | throw (IO.userError s!"malformed RVFI field: {field}")
    let some value := LVec.ofString? bits
      | throw (IO.userError s!"malformed RVFI bits: {field}")
    pure (name, value)
  return ⟨vals⟩

def imageWords (image : Memory) (extent : Nat) : ImageWords :=
  (List.range ((extent + 3) / 4)).map fun index =>
    let address := BitVec.ofNat 32 (4 * index)
    (address, loadVal image .word false address)

def bump (counts : Counts) (d : PayloadData) : Counts :=
  let counts := { counts with retired := counts.retired + 1 }
  let i? := Fetched.decode (.word d.payload.insn)
  match i? with
  | none => { counts with traps := counts.traps + 1 }
  | some i =>
      if d.payload.trap == 1 then { counts with traps := counts.traps + 1 }
      else if picoCounter i then { counts with counters := counts.counters + 1 }
      else match i with
        | .mem .. => { counts with memory := counts.memory + 1 }
        | .alu .add _ (.reg _) (.imm _) => { counts with addi := counts.addi + 1 }
        | _ => { counts with other := counts.other + 1 }

def replayImage (file : System.FilePath) (initial : Counts) : IO Counts := do
  let data ← IO.FS.readBinFile (file.withExtension "bin")
  let image := fun (a : Word) => BitVec.ofNat 8 (data[a.toNat]?.getD 0).toNat
  let lines ← IO.FS.lines file
  let extentLine :: rows := lines.toList
    | throw (IO.userError s!"{file}: missing image extent")
  let some extent := extentLine.toNat?
    | throw (IO.userError s!"{file}: malformed image extent")
  let mut state : TraceState := { imageWords := imageWords image extent }
  let mut counts := initial
  let mut order := 0
  for line in rows do
    let ports ← parseFields (line.splitOn " ")
    let some d := readPayloadData "rvfi_" ports
      | throw (IO.userError s!"{file}: active row has unknown required payload")
    let some next := RvfiBoundary.acceptsStep picorv32RvfiProfile state order d
      | throw (IO.userError s!"{file}: shared RVFI boundary rejected row {order}")
    state := next
    counts := bump counts d
    order := order + 1
  return counts

end PicoRvfiImageReplay

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected linked RV32UI image rows")
  let counts ← args.foldlM (init := {}) fun counts file =>
    PicoRvfiImageReplay.replayImage (System.FilePath.mk file) counts
  IO.println s!"Lean image-driven RVFI replay: {counts.retired} retirements, {counts.addi} ADDI, traps={counts.traps}, counters={counts.counters}, memory={counts.memory}, other={counts.other}"
