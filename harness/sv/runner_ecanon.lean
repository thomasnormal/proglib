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

def rowWithout (names : List String) (row : SvState) : SvState :=
  row.filter fun (name, _value) => !names.contains name

def rowValue? (name : String) (row : SvState) : Option LVec :=
  row.find? (fun (n, _value) => n == name) |>.map (·.2)

def applySteps (d : CoreMemDesign) : CoreMemState → List SvState → Res CoreMemState
  | st, [] => .ok st
  | st, row :: rest => do
      let next ← d.stepRoute st row
      applySteps d next rest

end SvCanonicalEHarness

open SvCanonicalEHarness in
def runOne (argv : List String) (serverOutput : Option IO.FS.Stream := none) : IO UInt32 := do
  let out ← match serverOutput with
    | some stream => pure stream
    | none => IO.getStdout
  let batch ← IO.mkRef ([] : List String)
  let emit (line : String) : IO Unit := do
    match serverOutput with
    | some _ =>
      let old ← batch.get
      batch.set (old ++ [line])
    | none => out.putStrLn line
  let finish (rc : UInt32) : IO UInt32 := do
    match serverOutput with
    | some _ =>
      let old ← batch.get
      let payload := String.intercalate (String.singleton (Char.ofNat 31)) old
      let err ← IO.getStderr
      err.write (s!"SVBATCH-RECORD {rc}\t{payload}\n").toUTF8
      err.flush
    | none => pure ()
    return rc
  let err (msg : String) : IO UInt32 := do
    emit s!"ERROR: {msg}"
    finish 1
  -- Loop failures return to the outer run, which emits the single batch
  -- record.  Calling `finish` here would duplicate that record.
  let fail (msg : String) : IO UInt32 := do
    emit s!"ERROR: {msg}"
    pure 1
  let argv := match argv with | [e, c, n, s, _p] => [e, c, n, s] | xs => xs
  match argv with
  | [envPath, casesPath, caseName, _sigma] => do
      let envText ← IO.FS.readFile ⟨envPath⟩
      let casesText ← IO.FS.readFile ⟨casesPath⟩
      let r : Except String (CoreMemDesign × List SvState × List String × Nat × String × String ×
          List (String × LVec)) := do
        let (pd, lib) ← loadHierString envText
        let cj ← Json.parse casesText
        let case ← findCase (← getArr cj "cases") caseName
        let (pd, args) ← resolvePoint pd (getOpt case "params")
        let flatTop := lib.isEmpty || GenItem.listInstFree pd.generates
        let d ← match if flatTop then PDesign.instantiateE2 pd args
            else PDesign.instantiateE2H pd lib args with
          | .ok d => pure d
          | .timeout => .error "instantiateE2: timeout"
          | .unsupported m => .error s!"instantiateE2: {m}"
        let stim0 ← (← getArr case "stimulus").toList.mapM (parseEntry d.scalar.decls.toList)
        let signals ← (← getArr case "signals").toList.mapM (·.getStr?)
        let fuel := (getOpt cj "fuel").bind (·.getNat?.toOption) |>.getD 4096
        let clock := (getOpt case "clock").bind (·.getStr?.toOption) |>.getD "clk"
        let edge := (getOpt case "clock_edge").bind (·.getStr?.toOption) |>.getD "posedge"
        -- A stimulus-declared start level, for an edge input named with both
        -- polarities (it has no inactive level): {"start_levels": {"x": "0"}}.
        let declared ← match getOpt case "start_levels" with
          | none => pure []
          | some obj => do
              let fields ← match obj with
                | .obj kvs => pure kvs.toArray.toList
                | _ => throw "start_levels must be an object"
              fields.mapM fun (name, v) => do
                match v.getStr? with
                | .ok "0" => pure (name, LVec.ofNat 1 0)
                | .ok "1" => pure (name, LVec.ofNat 1 1)
                | _ => throw s!"start_levels.{name} must be \"0\" or \"1\""
        pure (d, addClock stim0, signals, fuel, clock, edge, declared)
      match r with
      | .error e => err e
      | .ok (d, stim, signals, fuel, clock, edge, declared) =>
          -- The schedule status is printed for every loaded design (issue 13):
          -- it is never "established" and it is bounded (counts by kind, the
          -- first signals of each).  Machine-readable `OBLIGATION <kind> <signal>`
          -- lines: the first eight of each kind, then `OBLIGATIONS-MORE <kind> <n>`;
          -- every entry (with its message) when the environment sets
          -- ECANON_OBLIGATIONS=all.
          emit s!"STATUS {d.scheduleStatus}"
          let all := (← IO.getEnv "ECANON_OBLIGATIONS") == some "all"
          if all then
            for o in d.scheduleObligations do
              emit s!"OBLIGATION {o.kind} {o.signal} -- {o.message}"
          else
            let kinds := (d.scheduleObligations.map (·.kind)).eraseDups
            for k in kinds do
              let ks := d.scheduleObligations.filter (·.kind == k)
              for o in ks.take 8 do
                emit s!"OBLIGATION {o.kind} {o.signal}"
              if ks.length > 8 then
                emit s!"OBLIGATIONS-MORE {k} {ks.length - 8}"
          for dc in d.scalar.decls.toList do
            let sign := if dc.isSigned then "signed" else "unsigned"
            if dc.isInput then emit s!"PORT {dc.name} in {dc.width} {sign}"
            else if dc.isOutput then emit s!"PORT {dc.name} out {dc.width} {sign}"
          -- The run starts at `CoreMemDesign.startState`: time zero, then every
          -- edge input (and the row clock) driven to its inactive level, one
          -- action each, before the first row.
          let hasClock := d.scalar.decls.toList.any (fun dc => dc.name == clock)
          let extra := [(clock, edge == "negedge")]
          let edgeNames := match d.edgeInputLevels extra declared with
            | .ok levels => levels.map (·.1)
            | _ => []
          -- The ONE edge-input list of the row protocol (issue 13 round 3): the
          -- harness builds the testbench preamble and the per-row edge actions
          -- from these lines, in this order, so testbench and kernel agree.
          match d.edgeInputLevels extra declared with
          | .ok levels =>
              for (name, v) in levels do
                emit s!"EDGE {name} {SvState.showSignal (SvState.set [] name v) name}"
          | _ => pure ()
          match d.startStateRoute extra declared with
          | .timeout => err "canonical E start: timeout"
          | .unsupported m => err s!"canonical E start: unsupported: {m}"
          | .ok initial' =>
              let rec loop (k : Nat) (st : CoreMemState) : List SvState → IO UInt32
                | [] => pure 0
                | row :: rest => do
                    -- The row protocol: the data action is ONE update of all
                    -- data inputs (one `step`), and the design settles; every
                    -- other edge input then gets its own action, followed by
                    -- the active clock edge.
                    let dataRow := rowWithout edgeNames row
                    let otherRows := edgeNames.filterMap fun name =>
                      if name == clock then none else
                        rowValue? name row |>.map fun value => SvState.set [] name value
                    let active := if edge == "negedge" then LVec.ofNat 1 0 else LVec.ofNat 1 1
                    let beforeR := applySteps d st (dataRow :: otherRows)
                    match beforeR with
                    | .timeout => fail "canonical E step: timeout"
                    | .unsupported m => fail s!"canonical E step: unsupported: {m}"
                    | .ok before => match d.stepRoute before (driveClock d hasClock clock active []) with
                    | .timeout => fail "canonical E step: timeout"
                    | .unsupported m => fail s!"canonical E step: unsupported: {m}"
                    | .ok sampled =>
                        let inactive := if edge == "negedge" then LVec.ofNat 1 1 else LVec.ofNat 1 0
                        match d.stepRoute sampled (driveClock d hasClock clock inactive []) with
                        | .timeout => fail "canonical E return edge: timeout"
                        | .unsupported m => fail s!"canonical E return edge: unsupported: {m}"
                        | .ok returned => do
                        let cells := signals.map fun s => s!"{s}={SvState.showSignal (d.scalar.view sampled.scalar) s}"
                        emit (s!"CYCLE {k} " ++ " ".intercalate cells)
                        loop (k + 1) returned rest
              let rc ← loop 0 initial' stim
              finish rc
  | _ => err "usage: runner_ecanon.lean <envelope.sv.json> <cases2.json> <case> <src|rev> [<probes.json>]"

def readServerLine (input : IO.FS.Stream) : IO (Option String) := do
  let mut acc := ByteArray.empty
  let mut result : Option String := none
  let mut done := false
  while !done do
    let chunk ← input.read 1
    if chunk.size == 0 then
      result := if acc.size == 0 then none else String.fromUTF8? acc
      done := true
    else
      let b := chunk.toList.head!
      if b == 10 then
        result := String.fromUTF8? acc
        done := true
      else
        acc := acc.push b
  pure result

def runServer : IO UInt32 := do
  let input ← IO.getStdin
  let mut done := false
  while !done do
    let line? ← readServerLine input
    match line? with
    | none => done := true
    | some line =>
      let output ← IO.getStderr
      let _ ← runOne (line.splitOn "\t") (some output)
  pure 0

def main (argv : List String) : IO UInt32 :=
  match argv with
  | ["--server"] => runServer
  | xs => runOne xs
