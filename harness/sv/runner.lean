/-
# SV M0 differential-harness runner (Lean side)

Executed by `harness/sv/diff_test.py` as

  lake env lean --run harness/sv/runner.lean <envelope.sv.json> <cases.json> <case> <src|rev>

and prints one canonical line per cycle — `CYCLE <k> <name>=<binary> ...` —
identical in format to the Xcelium testbench's `$display` output (signals in
the case's `signals` order, values as `%b` strings with `x`/`z`). Any failure
(load error, `.timeout`, `.unsupported`) prints `ERROR: ...` on stderr and
exits nonzero.

## Envelope adapter (why this file has its own parser)

`LeanModels/Sv/Json.lean` was written against the design contract before
`docs/sv-envelope-schema.md` existed, and its vocabulary does NOT match the
real extractor output: the actual envelopes use `design.modules[]` with
separate `ports` (`dir: "in"|"out"`), `Var`/`Net` decls whose `init` is a
`Literal` *expression node*, process kind `AlwaysPosedge` with a `style`
field, and assignment `target`s that are `Ident` nodes — where `Json.lean`
expects a flat single-module payload, string targets, and `AlwaysFF`/`Always`
kinds. The adapter below parses the schema-doc vocabulary, reusing
`Json.lean`'s `parseExpr`/`parseUnaryOpName`/`parseBinOpName` (whose alternate
spellings DO cover the real expression nodes: `Literal.bits`, `Unary.operand`,
`Ternary.then/else`). Porting this adapter into `Json.lean` is an integration
item — the harness must not edit files it does not own.

Interpreter facts this runner relies on (`LeanModels/Sv/Semantics.lean`):
`run d σ fuel stim` = one `cycleStep` snapshot per stimulus entry; `σ_src` =
source order (Xcelium's empirical order), `σ_rev` = reverse; stimulus entries
only ever overwrite declared *input* ports, absent inputs hold.
-/

import Lean
import LeanModels.Sv.Json
import LeanModels.Sv.Semantics
import LeanModels.Sv.ClockGuard0
import LeanModels.Sv.PreemptGuard2

open Lean (Json)
open LeanModels.Sv

namespace SvHarness

/-! ## JSON field helpers (Json.lean's are private) -/

def getF (j : Json) (name : String) : Except String Json :=
  match j.getObjVal? name with
  | .ok v => .ok v
  | .error _ => .error s!"missing field '{name}'"

/-- Optional field: absent or `null` ↦ `none`. -/
def getFOpt (j : Json) (name : String) : Option Json :=
  match j.getObjVal? name with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def getStrF (j : Json) (name : String) : Except String String := do
  match (← getF j name).getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"field '{name}' is not a string"

def getNatF (j : Json) (name : String) : Except String Nat := do
  match (← getF j name).getNat? with
  | .ok n => .ok n
  | .error _ => .error s!"field '{name}' is not a Nat"

def getArrF (j : Json) (name : String) : Except String (Array Json) := do
  match (← getF j name).getArr? with
  | .ok a => .ok a
  | .error _ => .error s!"field '{name}' is not an array"

def unsupportedText (j : Json) : String :=
  (getFOpt j "text").bind (·.getStr?.toOption) |>.getD ""

/-! ## Envelope adapter: docs/sv-envelope-schema.md → `Design` -/

/-- Assignment/continuous-assign target: the schema guarantees an `Ident`
expression node in M0. -/
def targetName (j : Json) : Except String String := do
  match ← parseExpr j with
  | .ident n => .ok n
  | .unsupported svKind _ => .error s!"unsupported assignment target ({svKind})"
  | _ => .error "assignment target is not a plain identifier"

/-- Statement nodes per the schema doc (`Block.stmts`, expr-node targets,
`If.then/else`). Expressions inside delegate to `Json.lean`'s `parseExpr`. -/
partial def parseStmtE (j : Json) : Except String Stmt := do
  let kind ← getStrF j "kind"
  match kind with
  | "Block" =>
      return .block (← (← getArrF j "stmts").mapM parseStmtE)
  | "BlockingAssign" =>
      return .blockingAssign (← targetName (← getF j "target"))
        (← parseExpr (← getF j "value"))
  | "NonblockingAssign" =>
      return .nbaAssign (← targetName (← getF j "target"))
        (← parseExpr (← getF j "value"))
  | "If" =>
      let elseBranch ← match getFOpt j "else" with
        | none => pure none
        | some je => pure (some (← parseStmtE je))
      return .ifStmt (← parseExpr (← getF j "cond"))
        (← parseStmtE (← getF j "then")) elseBranch
  | "Unsupported" =>
      return .unsupported (← getStrF j "sv_kind") (unsupportedText j)
  | k => .error s!"unknown statement kind '{k}'"

/-- Process nodes: `AlwaysPosedge` (style `always_ff`/`always`),
`AlwaysComb`, `Assign`, `Unsupported`. -/
def parseProcessE (j : Json) : Except String Process := do
  let kind ← getStrF j "kind"
  match kind with
  | "AlwaysPosedge" =>
      let clock ← getStrF j "clock"
      let body ← parseStmtE (← getF j "body")
      let edge := (getFOpt j "edge").bind (·.getStr?.toOption) |>.getD "pos"
      if edge != "pos" then
        if edge == "neg" then
          return .unsupported "SignalEventControl:NegEdge"
            "negative-edge clock is outside the M0 cycle harness"
        else
          return .unsupported "SignalEventControl:edge"
            s!"unknown clock edge '{edge}'"
      match ← getStrF j "style" with
      | "always_ff" => return .alwaysFF clock body
      | "always" => return .alwaysPlain clock body
      | s => .error s!"unknown AlwaysPosedge style '{s}'"
  | "AlwaysComb" =>
      return .alwaysComb (← parseStmtE (← getF j "body"))
  | "Assign" =>
      return .assign (← targetName (← getF j "target"))
        (← parseExpr (← getF j "value"))
  | "Primitive" =>
      let op ← getStrF j "op"
      let target ← targetName (← getF j "target")
      let inputs ← (← getArrF j "inputs").mapM parseExpr
      if !admittedPrimitiveOp op then
        return (.unsupported "PrimitiveInstanceSymbol:PrimitiveInstance"
          s!"logic primitive '{op}' is outside the admitted truth-table gate set")
      let n := inputs.size
      let legalArity :=
        if op == "buf" || op == "not" then n == 1 else n > 0
      if !legalArity then
        return (.unsupported "PrimitiveInstanceSymbol:PrimitiveInstance"
          s!"logic primitive '{op}' requires {if op == "buf" || op == "not" then "one" else "one or more"} scalar inputs")
      return .primitiveMany op target inputs
  | "Unsupported" =>
      return .unsupported (← getStrF j "sv_kind") (unsupportedText j)
  | k => .error s!"unknown process kind '{k}'"

/-- `Port` → `Decl` (`dir: "in"|"out"`; unsupported ports are load errors —
the harness needs every port drivable/sampleable). -/
def parsePortE (j : Json) : Except String Decl := do
  match ← getStrF j "kind" with
  | "Port" =>
      let name ← getStrF j "name"
      let width ← getNatF j "width"
      let isSigned := (getFOpt j "signed").bind (·.getBool?.toOption) |>.getD false
      let twoState ← match getFOpt j "two_state" with
        | none => pure false
        | some value => value.getBool?
      let isNet ← match getFOpt j "net" with
        | none => pure false
        | some value => value.getBool?
      let direction ← getStrF j "dir"
      let init ← match direction, getFOpt j "init" with
        | "out", some initializer =>
            match evalExpr 4096 [] (← parseExpr initializer) with
            | .ok value => pure (some value)
            | .unsupported message => throw s!"port '{name}' initializer: {message}"
            | .timeout => throw s!"port '{name}' initializer exhausted fuel"
        | _, _ => pure none
      match direction with
      | "in" => return { name, width, isSigned, twoState, isInput := true }
      | "out" => return { name, width, isSigned, twoState, isOutput := true, isNet, init }
      | d => .error s!"port '{name}': unknown dir '{d}'"
  | "Unsupported" =>
      .error s!"unsupported port ({(getStrF j "sv_kind").toOption.getD "?"})"
  | k => .error s!"unknown port kind '{k}'"

/-- `Var`/`Net` → `Decl`. `init` is a `Literal` expression node in M0 (a
non-literal `Net` init would be an implicit continuous-assign driver — absent
from the M0 examples, rejected loudly here). -/
def parseDeclE (j : Json) : Except String Decl := do
  let kind ← getStrF j "kind"
  match kind with
  | "Var" | "Net" =>
      let name ← getStrF j "name"
      let width ← getNatF j "width"
      let isSigned := (getFOpt j "signed").bind (·.getBool?.toOption) |>.getD false
      let init ← match getFOpt j "init" with
        | none => pure none
        | some ji =>
            match ← parseExpr ji with
            | .lit v => pure (some v)
            | _ => .error s!"decl '{name}': non-literal initializer (outside M0 harness support)"
      let twoState ← match getFOpt j "two_state" with
        | none => pure false
        | some value => value.getBool?
      return { name, width, isSigned, twoState, isNet := kind == "Net", init }
  | "Unsupported" =>
      .error s!"unsupported decl ({(getStrF j "sv_kind").toOption.getD "?"})"
  | k => .error s!"unknown decl kind '{k}'"

/-- One `Module` payload → `Design` (decls = ports first, then vars/nets, in
source order — `initState`/`σ_src` order). Unsupported members in `others`
become an `unsupported` process so the interpreter is loud, not silent. -/
def parseModuleE (j : Json) : Except String Design := do
  let name ← getStrF j "name"
  let ports ← (← getArrF j "ports").mapM parsePortE
  let vars ← (← getArrF j "decls").mapM parseDeclE
  let mut processes ← (← getArrF j "processes").mapM parseProcessE
  let primitiveNodes ← match getFOpt j "primitives" with
    | none => pure #[]
    | some jp =>
        match jp.getArr? with
        | .ok nodes => pure nodes
        | .error _ => throw "field 'primitives' is not an array"
  for primitive in primitiveNodes do
    processes := processes.push (← parseProcessE primitive)
  let others ← getArrF j "others"
  if !others.isEmpty then
    processes := processes.push
      (.unsupported "ModuleOthers" s!"{others.size} unsupported module member(s)")
  return { name, decls := ports ++ vars, processes }

/-- Full envelope text → `Design`. Validates `schema_version`/`language` and
the M0 single-module shape. -/
def loadEnvelopeDesign (text : String) : Except String Design := do
  let j ← Json.parse text
  let sv ← getStrF j "schema_version"
  unless sv == "sv-0.1" do throw s!"unsupported schema_version '{sv}' (want sv-0.1)"
  let lang ← getStrF j "language"
  unless lang == "systemverilog" do throw s!"unsupported language '{lang}'"
  let design ← getF j "design"
  let modules ← getArrF design "modules"
  let dOthers ← getArrF design "others"
  unless dOthers.isEmpty do throw s!"design.others is non-empty ({dOthers.size} node(s))"
  match modules with
  | #[m] => parseModuleE m
  | ms => .error s!"expected exactly one module in the envelope, got {ms.size}"

/-! ## Cases -/

/-- One stimulus object → `SvState`: input-port name ↦ MSB-first binary
string at the exact declared width. Non-input or undeclared names and width
mismatches are loud (they would silently diverge from the testbench). -/
def parseStim (d : Design) (j : Json) : Except String SvState := do
  let obj ← match j.getObj? with
    | .ok o => pure o
    | .error _ => .error "stimulus entry is not an object"
  let pairs : Array (String × Json) := obj.foldl (fun acc k v => acc.push (k, v)) #[]
  pairs.foldlM (init := ([] : SvState)) fun st (name, vj) => do
    let s ← match vj.getStr? with
      | .ok s => pure s
      | .error _ => .error s!"stimulus '{name}': value is not a string"
    let some v := LVec.ofString? s
      | .error s!"stimulus '{name}': bad binary string {s.quote} (digits 0 1 x z _)"
    match d.decls.find? (·.name == name) with
    | none => .error s!"stimulus name '{name}' is not declared in the design"
    | some dc =>
        unless dc.isInput do throw s!"stimulus name '{name}' is not an input port"
        unless v.width == dc.width do
          throw s!"stimulus '{name}': width {v.width} ≠ declared width {dc.width}"
        return SvState.set st name v

structure Prepared where
  design : Design
  fuel : Nat
  signals : Array String
  stim : List SvState

/-- Load envelope + cases file, select the named case, cross-check it. -/
def prepare (envText casesText caseName : String) : Except String Prepared := do
  let d ← loadEnvelopeDesign envText
  if let some (k, msg) := d.clockReport then
    throw s!"{k}: {msg}"
  -- The M0 cycle route is process-atomic, but IEEE 1800-2023 §4.7 permits
  -- mid-process suspension.  Refuse unsafe cross-process windows at this
  -- route boundary; `run` itself remains the source-shaped executor.
  if let some (k, msg) := d.preemptionReport then
    throw s!"{k}: {msg}"
  let cj ← Json.parse casesText
  let fuel := ((getF cj "fuel").toOption.bind (·.getNat?.toOption)).getD 1000
  let arr ← getArrF cj "cases"
  let some c := arr.find? fun c => (getStrF c "name").toOption == some caseName
    | .error s!"no case named '{caseName}' in cases.json"
  let ex ← getStrF c "example"
  unless ex == d.name do
    throw s!"case example '{ex}' ≠ envelope module '{d.name}'"
  let signals ← (← getArrF c "signals").mapM fun s =>
    match s.getStr? with
    | .ok n => .ok n
    | .error _ => .error "signals entries must be strings"
  for n in signals do
    unless d.decls.any (·.name == n) do
      throw s!"sampled signal '{n}' is not declared in the design"
  let stim ← (← getArrF c "stimulus").toList.mapM (parseStim d)
  return { design := d, fuel, signals, stim }

/-- The canonical per-cycle line, identical to the testbench's
`$display("CYCLE %0d <name>=%b ...")`. -/
def lineFor (signals : Array String) (k : Nat) (st : SvState) : String :=
  String.intercalate " "
    (s!"CYCLE {k}" :: signals.toList.map fun n => s!"{n}={SvState.showSignal st n}")

end SvHarness

/-! The server protocol keeps the M0 runner alive across rows. Each input line
    is one tab-separated invocation of `runOne`; the status marker ends that
    invocation. This avoids repeating Lake and import elaboration for every
    differential row while preserving the standalone command contract. -/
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

open SvHarness in
def runOne (args : List String) (serverOutput : Option IO.FS.Stream := none) : IO UInt32 := do
  let batch ← IO.mkRef ([] : List String)
  let emit (line : String) : IO Unit := do
    match serverOutput with
    | some _ =>
        let old ← batch.get
        batch.set (old ++ [line])
    | none => IO.println line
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
  let fail (msg : String) (rc : UInt32 := 1) : IO UInt32 := do
    match serverOutput with
    | some _ => emit s!"ERROR: {msg}"
    | none => IO.eprintln s!"ERROR: {msg}"
    finish rc
  -- The reporter's sv-0.2 envelopes have one canonical runner. Keep this
  -- command name as the M0 entry point for sv-0.1, but delegate newer
  -- envelopes instead of sending them through the incompatible adapter.
  let useCanonical ← match args with
  | envPath :: _ =>
      let envText ← IO.FS.readFile envPath
      -- Inspect the parser-owned JSON field rather than matching one
      -- pretty-printing layout. The differential harness may receive
      -- compact or differently indented envelopes, and all sv-0.2 inputs
      -- must reach the one canonical E runner.
      pure <| match Json.parse envText with
        | .ok j =>
            (j.getObjVal? "schema_version").toOption.bind
              (·.getStr?.toOption) == some "sv-0.2"
        | .error _ => false
  | [] => pure false
  if useCanonical then
    let child ← IO.Process.output {
      cmd := "lake"
      args := (#["env", "lean", "--run", "harness/sv/runner_ecanon.lean"] ++
        args.toArray)
    }
    match serverOutput with
    | some _ =>
        for line in child.stdout.splitOn "\n" do
          if line != "" then emit line
        for line in child.stderr.splitOn "\n" do
          if line != "" then emit line
    | none =>
        if child.stdout != "" then IO.print child.stdout
        if child.stderr != "" then IO.eprint child.stderr
    return ← finish child.exitCode
  match args with
  | [envPath, casesPath, caseName, sigmaName] =>
    let σ ← match sigmaName with
      | "src" => pure σ_src
      | "rev" => pure σ_rev
      | s => return ← fail s!"unknown sigma '{s}' (want src|rev)" 2
    let envText ← IO.FS.readFile envPath
    let casesText ← IO.FS.readFile casesPath
    match prepare envText casesText caseName with
    | .error e => return ← fail e
    | .ok p =>
        match LeanModels.Sv.run p.design σ p.fuel p.stim with
        | .ok snaps =>
            let mut k := 0
            for st in snaps do
              emit (lineFor p.signals k st)
              k := k + 1
            return ← finish 0
        | .timeout =>
            return ← fail "interpreter timeout (fuel exhausted — combinational loop?)"
        | .unsupported msg =>
            return ← fail s!"unsupported: {msg}"
  | _ =>
    return ← fail "usage: lake env lean --run harness/sv/runner.lean <envelope.sv.json> <cases.json> <case> <src|rev>" 2

def runServer : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStderr
  let mut done := false
  while !done do
    let line? ← readServerLine input
    match line? with
    | none => done := true
    | some line =>
        let _ ← runOne (line.splitOn "\t") (some output)
  pure 0

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--server"] => runServer
  | xs => runOne xs
