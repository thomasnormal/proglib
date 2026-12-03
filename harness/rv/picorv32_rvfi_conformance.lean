import LeanModels.Refine.RvfiPlatform

/-!
# Lean-evaluated PicoRV32 RVFI conformance

The Python companion only decompresses the pinned receipt and invokes this
runner.  Header validation, RVFI port ingestion, mask-aware x handling,
platform policy, the shared `Fetched.decode`, and the architectural
`isaStepWith` call all execute here.
-/

open LeanModels.Rv
open LeanModels.Refine
open LeanModels.Refine.RvfiPorts
open LeanModels.Sv.Observe

namespace PicoRvfiConformance

def parseSample (fields : List String) : IO PortSample := do
  let vals ← fields.drop 2 |>.mapM fun field => do
    let [name, bits] := field.splitOn "="
      | throw (IO.userError s!"malformed RVFI field: {field}")
    let some value := LeanModels.Sv.LVec.ofString? bits
      | throw (IO.userError s!"malformed four-state field: {field}")
    pure (name, value)
  return ⟨vals⟩

def readValid (sample : PortSample) : Option Bool := do
  let valid ← readBits 1 sample "rvfi_valid"
  some (valid.toNat == 1)

def checkHeader (lines : Array String) : IO Unit := do
  if lines.size < 6 then throw (IO.userError "RVFI receipt has no six-line header")
  unless lines[0]!.endsWith "3df703cd52d5f0d8224e3c50bf03c6cb70efff98" do
    throw (IO.userError "unexpected riscv-tests suite pin")
  unless lines[1]!.endsWith "ef203c2b0a3fb793280f5114941416c425c5b461" do
    throw (IO.userError "unexpected PicoRV32 core pin")
  unless lines[4]!.contains "Icarus Verilog version 13.0" do
    throw (IO.userError "missing Icarus 13.0 provenance")
  unless lines[5]!.contains "xrun(64)" && lines[5]!.contains "24.03-s004" do
    throw (IO.userError "missing Xcelium 24.03 provenance")

structure Counts where
  images : Nat := 0
  rows : Nat := 0
  accepted : Nat := 0
  traps : Nat := 0
  counters : Nat := 0
  memory : Nat := 0
  other : Nat := 0
  deriving Repr

abbrev CrossState := TraceState

inductive RowClass where
  | trap | counter | memory | other
  deriving DecidableEq

def classifyRow (d : PayloadData) : RowClass :=
  if d.payload.trap == 1 then .trap
  else match Fetched.decode (.word d.payload.insn) with
    | some i => if picoCounter i then .counter else
      match i with
      | .mem .. => .memory
      | _ => .other
    | none => .other

def updateCounts (counts : Counts) (kind : RowClass) : Counts :=
  match kind with
  | .trap => { counts with traps := counts.traps + 1 }
  | .counter => { counts with counters := counts.counters + 1 }
  | .memory => { counts with memory := counts.memory + 1 }
  | .other => { counts with other := counts.other + 1 }

def fetchWord? (sample : PortSample) : Option (Word × Word) := do
  let instr ← readBits 1 sample "mem_instr"
  if instr != 1 then none else
    let address ← readBits 32 sample "mem_addr"
    let value ← readBits 32 sample "mem_rdata"
    some (address, value)

def checkRow (image : String) (order : Nat) (line : String) (state : CrossState) :
    IO (Bool × CrossState × Option RowClass) := do
  let sample ← parseSample (line.splitOn " ")
  let imageWords ← match fetchWord? sample with
    | none => pure state.imageWords
    | some (address, value) =>
        match LeanModels.Refine.addImageWord state.imageWords address value with
        | some words => pure words
        | none => throw (IO.userError s!"{image}: instruction image changed at {address}")
  let state := { state with imageWords := imageWords }
  match readValid sample with
  | some false => return (false, state, none)
  | none => throw (IO.userError s!"{image}: rvfi_valid is unknown or malformed")
  | some true =>
      let some payload := readPayloadData "rvfi_" sample
        | throw (IO.userError s!"{image}: active row has an unknown meaningful payload")
      unless payload.payload.order.toNat == order do
        throw (IO.userError s!"{image}: RVFI order is not chronological")
      let i? := Fetched.decode (.word payload.payload.insn)
      let some next := RvfiBoundary.acceptsStep picorv32RvfiProfile state order payload
        | throw (IO.userError s!"{image}: shared Lean cross-row platform/ISA contract rejected row {order}")
      return (true, next, some (classifyRow payload))

def run (path : System.FilePath) : IO Counts := do
  let lines ← IO.FS.lines path
  checkHeader lines
  let mut counts : Counts := {}
  let mut currentImage := ""
  let mut order := 0
  let mut state : CrossState := {}
  for line in lines do
    match line.splitOn " " with
    | "IMAGE" :: name :: _ =>
        currentImage := name
        counts := { counts with images := counts.images + 1 }
        order := 0
        state := {}
    | "CYCLE" :: _ =>
        if currentImage == "" then throw (IO.userError "cycle before IMAGE")
        let (accepted, nextState, kind?) ← checkRow currentImage order line state
        state := nextState
        if accepted then
          counts := { counts with rows := counts.rows + 1, accepted := counts.accepted + 1 }
          if let some kind := kind? then counts := updateCounts counts kind
          order := order + 1
    | _ => pure ()
  return counts

end PicoRvfiConformance

def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: lake env lean --run harness/rv/picorv32_rvfi_conformance.lean <receipt>"; return 2
  let counts ← PicoRvfiConformance.run path
  IO.println s!"RVFI-CONFORMANCE {counts.accepted}/{counts.rows} rows, {counts.images}/43 images (traps={counts.traps}, counters={counts.counters}, memory={counts.memory}, other={counts.other})"
  if counts.images = 43 && counts.rows = 13668 && counts.accepted = 13668 then
    return 0
  IO.eprintln s!"unexpected Lean conformance counts: images={counts.images}, rows={counts.rows}, accepted={counts.accepted}"
  return 1
