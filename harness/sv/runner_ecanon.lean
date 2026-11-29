/- Canonical-E differential backend.  It executes `CoreMemDesign.step`, the
source-shaped canonical E slot with native memory and the same refusal path as
the elaborator. -/

import Lean
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

open Lean (Json)
open LeanModels.Sv
open LeanModels.Sv.Kernel

namespace SvCanonicalEHarness

def getF (j : Json) (name : String) : Except String Json :=
  match j.getObjVal? name with
  | .ok v => .ok v
  | .error _ => .error s!"missing field '{name}'"

def getOpt (j : Json) (name : String) : Option Json :=
  match j.getObjVal? name with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def getStr (j : Json) (name : String) : Except String String := do
  match (← getF j name).getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"field '{name}' is not a string"

def getArr (j : Json) (name : String) : Except String (Array Json) := do
  match (← getF j name).getArr? with
  | .ok a => .ok a
  | .error _ => .error s!"field '{name}' is not an array"

def findCase (cases : Array Json) (name : String) : Except String Json := do
  for c in cases do
    if (← getStr c "name") == name then return c
  .error s!"case '{name}' not found"

def resolvePoint (pd : PDesign) (paramsJ : Option Json) : Except String (PDesign × List Int) :=
  pd.atPoint <| pd.params.map fun p =>
    match paramsJ with
    | some j => (j.getObjVal? p.name).toOption.bind (·.getInt?.toOption)
    | none => none

def parseEntry (decls : List Decl) (j : Json) : Except String SvState := do
  match j with
  | .obj kvs =>
      let mut st : SvState := []
      for (name, v) in kvs.toArray do
        let bits ← match v.getStr? with
          | .ok s => pure s
          | .error _ => .error s!"stimulus '{name}' is not a string"
        let some lv := LVec.ofString? bits
          | .error s!"stimulus '{name}': bad digits {bits}"
        let some dc := decls.find? (·.name == name)
          | .error s!"stimulus '{name}': not a declared signal"
        unless dc.isInput do .error s!"stimulus '{name}': not an input port"
        unless lv.width == dc.width do
          .error s!"stimulus '{name}': width {lv.width} ≠ port width {dc.width}"
        st := st ++ [(name, lv)]
      return st
  | _ => .error "stimulus entry is not an object"

def setClock (E : CoreMemDesign) (clock : String) (value : LVec) (st : CoreMemState) : CoreMemState :=
  E.compactScalar st (SvState.set (E.scalar.view st.scalar) clock value)

def driveClock (E : CoreMemDesign) (hasClock : Bool) (clock : String)
    (value : LVec) (row : SvState) : SvState :=
  if hasClock then SvState.set row clock value else row

def addClock : List SvState → List SvState
  | [] => []
  | row :: rest =>
      row :: addClock rest

def edgeSpecsProc : CoreMemProc → List (String × String)
  | .edge p =>
      (p.clock, if p.edge == .negedge then "negedge" else "posedge") ::
        match p.reset with
        | none => []
        | some r => [(r, if p.resetHigh then "posedge" else "negedge")]
  | .event events _ => events.map fun e =>
      (e.signal, match e.edge with
        | .posedge => "posedge"
        | .negedge => "negedge"
        | .any => "any")
  | _ => []

def edgeSpecs (d : CoreMemDesign) (clock edge : String) : List (String × String) :=
  let discovered := d.processes.toList.flatMap edgeSpecsProc
  let discovered := if discovered.any (fun x => x.1 == clock) then discovered
    else discovered ++ [(clock, edge)]
  let inputs := d.scalar.decls.toList.filter (fun dc => dc.isInput) |>.map (·.name)
  let rec keep (seen : List String) : List (String × String) → List (String × String)
    | [] => []
    | (name, polarity) :: rest =>
        if !inputs.contains name || seen.contains name then keep seen rest
        else (name, polarity) :: keep (name :: seen) rest
  let kept := keep [] discovered
  let names := d.scalar.decls.toList.map (·.name)
  let rank := fun name => names.findIdx? (· == name) |>.getD names.length
  kept.toArray.qsort (fun a b => rank a.1 < rank b.1) |>.toList

def rowWithout (names : List String) (row : SvState) : SvState :=
  row.filter fun (name, _value) => !names.contains name

def rowValue? (name : String) (row : SvState) : Option LVec :=
  row.find? (fun (n, _value) => n == name) |>.map (·.2)

def edgeInactive (polarity : String) : LVec :=
  if polarity == "negedge" then LVec.ofNat 1 1 else LVec.ofNat 1 0

def applySteps (d : CoreMemDesign) : CoreMemState → List SvState → Res CoreMemState
  | st, [] => .ok st
  | st, row :: rest => do
      let next ← d.step st row
      applySteps d next rest

end SvCanonicalEHarness

open SvCanonicalEHarness in
def main (argv : List String) : IO UInt32 := do
  let err (msg : String) : IO UInt32 := do
    (← IO.getStderr).putStrLn s!"ERROR: {msg}"
    return 1
  let argv := match argv with | [e, c, n, s, _p] => [e, c, n, s] | xs => xs
  match argv with
  | [envPath, casesPath, caseName, _sigma] => do
      let envText ← IO.FS.readFile ⟨envPath⟩
      let casesText ← IO.FS.readFile ⟨casesPath⟩
      let r : Except String (CoreMemDesign × List SvState × List String × Nat × String × String) := do
        let (pd, lib) ← loadHierString envText
        let cj ← Json.parse casesText
        let case ← findCase (← getArr cj "cases") caseName
        let (pd, args) ← resolvePoint pd (getOpt case "params")
        let d ← match if lib.isEmpty then PDesign.instantiateE2 pd args
            else PDesign.instantiateE2H pd lib args with
          | .ok d => pure d
          | .timeout => .error "instantiateE2: timeout"
          | .unsupported m => .error s!"instantiateE2: {m}"
        let stim0 ← (← getArr case "stimulus").toList.mapM (parseEntry d.scalar.decls.toList)
        let signals ← (← getArr case "signals").toList.mapM (·.getStr?)
        let fuel := (getOpt cj "fuel").bind (·.getNat?.toOption) |>.getD 4096
        let clock := (getOpt case "clock").bind (·.getStr?.toOption) |>.getD "clk"
        let edge := (getOpt case "clock_edge").bind (·.getStr?.toOption) |>.getD "posedge"
        pure (d, addClock stim0, signals, fuel, clock, edge)
      match r with
      | .error e => err e
      | .ok (d, stim, signals, fuel, clock, edge) =>
          let out ← IO.getStdout
          for dc in d.scalar.decls.toList do
            let sign := if dc.isSigned then "signed" else "unsigned"
            if dc.isInput then out.putStrLn s!"PORT {dc.name} in {dc.width} {sign}"
            else if dc.isOutput then out.putStrLn s!"PORT {dc.name} out {dc.width} {sign}"
          match d.initialState with
          | .timeout => err "canonical E initial: timeout"
          | .unsupported m => err s!"canonical E initial: unsupported: {m}"
          | .ok initial =>
              let hasClock := d.scalar.decls.toList.any (fun dc => dc.name == clock)
              let specs := edgeSpecs d clock edge
              let edgeNames := specs.map (·.1)
              let preamble := specs.map fun (name, polarity) =>
                SvState.set [] name (edgeInactive polarity)
              match applySteps d initial preamble with
              | .timeout => err "canonical E preamble: timeout"
              | .unsupported m => err s!"canonical E preamble: unsupported: {m}"
              | .ok initial' =>
              let rec loop (k : Nat) (st : CoreMemState) : List SvState → IO UInt32
                | [] => pure 0
                | row :: rest => do
                    -- Data settles first.  Every other edge input then gets
                    -- its own action, followed by the active clock edge.
                    let dataRow := rowWithout edgeNames row
                    let otherRows := specs.filterMap fun (name, _polarity) =>
                      if name == clock then none else
                        rowValue? name row |>.map fun value => SvState.set [] name value
                    let active := if edge == "negedge" then LVec.ofNat 1 0 else LVec.ofNat 1 1
                    let beforeR := applySteps d st (dataRow :: otherRows)
                    match beforeR with
                    | .timeout => err "canonical E step: timeout"
                    | .unsupported m => err s!"canonical E step: unsupported: {m}"
                    | .ok before => match d.step before (driveClock d hasClock clock active []) with
                    | .timeout => err "canonical E step: timeout"
                    | .unsupported m => err s!"canonical E step: unsupported: {m}"
                    | .ok sampled =>
                        let inactive := if edge == "negedge" then LVec.ofNat 1 1 else LVec.ofNat 1 0
                        match d.step sampled (driveClock d hasClock clock inactive []) with
                        | .timeout => err "canonical E return edge: timeout"
                        | .unsupported m => err s!"canonical E return edge: unsupported: {m}"
                        | .ok returned => do
                        let cells := signals.map fun s => s!"{s}={SvState.showSignal (d.scalar.view sampled.scalar) s}"
                        out.putStrLn (s!"CYCLE {k} " ++ " ".intercalate cells)
                        loop (k + 1) returned rest
              loop 0 initial' stim
  | _ => err "usage: runner_ecanon.lean <envelope.sv.json> <cases2.json> <case> <src|rev> [<probes.json>]"
