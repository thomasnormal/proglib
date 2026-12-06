/-
Source-shaped one-rank memory runner for the phase-2 differential harness.
It is deliberately separate from runner2: the legacy Design2/SvState view
cannot represent an unpacked cell, while this runner keeps the PDecl and
MemState route intact.  The command-line shape is the same as runner2; the
sigma and optional probe arguments are accepted for harness compatibility.
-/

import Lean
import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemPreemptGuard

open Lean (Json)
open LeanModels.Sv
open LeanModels.Sv.Kernel

namespace SvMemHarness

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

def parseEntry (d : MemDesign2) (j : Json) : Except String SvState := do
  match j with
  | .obj kvs =>
      let mut st : SvState := []
      for (name, v) in kvs.toArray do
        let bits ← match v.getStr? with
          | .ok s => pure s
          | .error _ => .error s!"stimulus '{name}' is not a string"
        let some lv := LVec.ofString? bits
          | .error s!"stimulus '{name}': bad digits {bits}"
        let some dc := d.decls.find? (·.name == name)
          | .error s!"stimulus '{name}': not a declared signal"
        unless dc.isInput do .error s!"stimulus '{name}': not an input port"
        unless lv.width == dc.width do
          .error s!"stimulus '{name}': width {lv.width} ≠ port width {dc.width}"
        st := st ++ [(name, lv)]
      return st
  | _ => .error "stimulus entry is not an object"

def addClock : List SvState → List SvState
  | [] => []
  | s :: rest => s :: addClock rest

def setClock (clock : String) (value : LVec) (st : MemCycleState) : MemCycleState :=
  { st with scalar := SvState.set st.scalar clock value }

def driveClock (hasClock : Bool) (clock : String) (value : LVec) (row : SvState) : SvState :=
  if hasClock then SvState.set row clock value else row

def edgeSpecsProc : PProcess → List (String × String)
  | .alwaysFF clock _ | .alwaysPlain clock _ => [(clock, "posedge")]
  | .alwaysFFNegedge clock _ => [(clock, "negedge")]
  | .alwaysFFR clock reset _ resetHigh =>
      [(clock, "posedge"), (reset, if resetHigh then "posedge" else "negedge")]
  | .alwaysEvent events _ => events.map fun e =>
      (e.signal, match e.edge with
        | .posedge => "posedge"
        | .negedge => "negedge"
        | .any => "any"
        | .both => "both")
  | _ => []

def edgeSpecs (d : MemDesign2) (clock edge : String) : List (String × String) :=
  let discovered := d.processes.flatMap edgeSpecsProc
  let discovered := if discovered.any (fun x => x.1 == clock) then discovered
    else discovered ++ [(clock, edge)]
  let inputs := d.decls.filter (·.isInput) |>.map (·.name)
  let rec keep (seen : List String) : List (String × String) → List (String × String)
    | [] => []
    | (name, polarity) :: rest =>
        if !inputs.contains name || seen.contains name then keep seen rest
        else (name, polarity) :: keep (name :: seen) rest
  let kept := keep [] discovered
  let names := d.decls.map (·.name)
  let rank := fun name => names.findIdx? (· == name) |>.getD names.length
  kept.toArray.qsort (fun a b => rank a.1 < rank b.1) |>.toList

def rowWithout (names : List String) (row : SvState) : SvState :=
  row.filter fun (name, _value) => !names.contains name

def rowValue? (name : String) (row : SvState) : Option LVec :=
  row.find? (fun (n, _value) => n == name) |>.map (·.2)

def edgeInactive (polarity : String) : LVec :=
  if polarity == "negedge" then LVec.ofNat 1 1 else LVec.ofNat 1 0

def applyMemSteps (d : MemDesign2) (fuel : Nat) : MemCycleState → List SvState → Res MemCycleState
  | st, [] => .ok st
  | st, row :: rest => do
      let next ← memStep d fuel row st
      applyMemSteps d fuel next rest

def runMemEdges (d : MemDesign2) (fuel : Nat) (clock edge : String)
    (hasClock : Bool) (specs : List (String × String))
    (st : MemCycleState) (rows : List SvState) : Res (List SvState) :=
  if edge == "both" then
    .unsupported "PEventEdge:both"
  else
    match rows with
    | [] => .ok []
    | input :: rest => do
        let edgeNames := specs.map (·.1)
        let dataRow := rowWithout edgeNames input
        let otherRows := specs.filterMap fun (name, _polarity) =>
          if name == clock then none else
            rowValue? name input |>.map fun value => SvState.set [] name value
        let active := if edge == "negedge" then LVec.ofNat 1 0 else LVec.ofNat 1 1
        let settled ← applyMemSteps d fuel st (dataRow :: otherRows)
        let activeState ← memStep d fuel (driveClock hasClock clock active []) settled
        let inactive := if edge == "negedge" then LVec.ofNat 1 1 else LVec.ofNat 1 0
        let returned ← memStep d fuel (driveClock hasClock clock inactive []) activeState
        let trace ← runMemEdges d fuel clock edge hasClock specs returned rest
        return activeState.scalar :: trace

end SvMemHarness

open SvMemHarness in
def main (argv : List String) : IO UInt32 := do
  let err (msg : String) : IO UInt32 := do
    (← IO.getStderr).putStrLn s!"ERROR: {msg}"
    return 1
  let argv := match argv with | [e, c, n, s, _p] => [e, c, n, s] | xs => xs
  match argv with
  | [envPath, casesPath, caseName, _sigma] => do
      let envText ← IO.FS.readFile ⟨envPath⟩
      let casesText ← IO.FS.readFile ⟨casesPath⟩
      let r : Except String (MemDesign2 × List SvState × List String × Nat × String × String) := do
        let (pd, lib) ← loadHierString envText
        unless lib.isEmpty do .error "memory runner does not admit hierarchy"
        match pd.crossCheck with
        | [] => pure ()
        | msgs => .error s!"crossCheck REFUSED: {String.intercalate " | " msgs}"
        let cj ← Json.parse casesText
        let case ← findCase (← getArr cj "cases") caseName
        let (pd, args) ← resolvePoint pd (getOpt case "params")
        -- Containment: the memory route reads declared widths and generate trips on the unbounded
        -- tier; where that differs from the 32-bit `int` reading (`PDesign.int32ConstChecks`) it refuses.
        match pd.int32ConstChecks args with
        | [] => pure ()
        | msgs => .error (String.intercalate " | " msgs)
        let d ← match instantiateMem2 pd args with
          | .ok d => pure d
          | .timeout => .error "instantiateMem2: timeout"
          | .unsupported m => .error s!"instantiateMem2: {m}"
        -- The source-shaped memory cycle is process-atomic, while IEEE
        -- 1800-2023 §4.7 permits mid-process suspension.  Guard this route
        -- before executing it; `runMem2` remains the low-level executor.
        if let some (k, msg) := d.memoryPreemptionReport then
          .error s!"{k}: {msg}"
        if let some (k, msg) := d.memoryOrderReport then
          .error s!"{k}: {msg}"
        let stim0 ← (← getArr case "stimulus").toList.mapM (parseEntry d)
        let clock := (getOpt case "clock").bind (·.getStr?.toOption)
        let edge := (getOpt case "clock_edge").bind (·.getStr?.toOption) |>.getD "posedge"
        let stim := addClock stim0
        let signals ← (← getArr case "signals").toList.mapM (·.getStr?)
        let fuel := (getOpt cj "fuel").bind (·.getNat?.toOption) |>.getD 1000
        pure (d, stim, signals, fuel, clock.getD "clk", edge)
      match r with
      | .error e => err e
      | .ok (d, stim, signals, fuel, clock, edge) =>
          let out ← IO.getStdout
          for dc in d.decls do
            let sign := if dc.isSigned then "signed" else "unsigned"
            if dc.isInput then out.putStrLn s!"PORT {dc.name} in {dc.width} {sign}"
            else if dc.isOutput then out.putStrLn s!"PORT {dc.name} out {dc.width} {sign}"
          match d.initStateRes with
          | .timeout => err "memory init: timeout"
          | .unsupported m => err s!"memory init: unsupported: {m}"
          | .ok initial =>
            match runMemInitial d fuel initial with
            | .timeout => err "memory initial: timeout"
            | .unsupported m => err s!"memory initial: unsupported: {m}"
            | .ok initial' =>
              let hasClock := d.decls.any (fun dc => dc.name == clock)
              let specs := edgeSpecs d clock edge
              let preamble := specs.map fun (name, polarity) =>
                SvState.set [] name (edgeInactive polarity)
              match applyMemSteps d fuel initial' preamble with
              | .timeout => err "runMem2 preamble: timeout"
              | .unsupported m => err s!"runMem2 preamble: unsupported: {m}"
              | .ok initial'' =>
              match runMemEdges d fuel clock edge hasClock specs initial'' stim with
              | .timeout => err "runMem2: timeout"
              | .unsupported m => err s!"runMem2: unsupported: {m}"
              | .ok trace =>
                let rec emit (k : Nat) : List SvState → IO Unit
                  | [] => pure ()
                  | st :: rest => do
                      let cells := signals.map fun s => s!"{s}={SvState.showSignal st s}"
                      out.putStrLn (s!"CYCLE {k} " ++ " ".intercalate cells)
                      emit (k + 1) rest
                emit 0 trace
                return 0
  | _ => err "usage: runner_mem2.lean <envelope.sv.json> <cases2.json> <case> <src|rev> [<probes.json>]"
