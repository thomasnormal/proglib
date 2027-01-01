import LeanModels.Sv.Kernel.Core1Elab
import LeanModels.Sv.Kernel.AggregateBridge
import LeanModels.Sv.Kernel.MemElab
import LeanModels.Sv.Loop2
import LeanModels.Sv.Plusargs
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Source-shaped one-rank memories in canonical E

This is the first memory extension of E-core-1.  The scalar part is the
canonical `Store`/`Elab1` store and its scalar NBA queue; unpacked storage is
one native `MemState`.  The source `PStmt` is retained, including a procedural
`forLoop`, and the loop is evaluated from `Loop2.headerSchema` at run time.

The adapter is deliberately small: one-rank unpacked declarations, retained edge clocks (including negative
edges), continuous scalar assignments, one-shot time-zero initialization,
and a retained plain `always @*` body with raw-read sensitivity.  It does not
lower a loop to a block, expand a memory into cells, or introduce another
memory representation.  Unknown and out-of-range memory indices use
`MemState.issueNba`/`readIndexId`, so issue-time NBA sampling and x/no-op
behavior are shared with the canonical memory component.
-/

namespace LeanModels.Sv.Kernel

open LeanModels.Sv

set_option autoImplicit false

/-! ## Source-shaped elaboration -/

structure CoreMemDecl where
  source : PDecl
  shape : MemShape
deriving Repr, Inhabited

structure CoreMemAggDecl where
  source : PDecl
  ty : AggType
  id : VarId
deriving Repr, Inhabited

structure CoreMemEdge where
  clock : String
  edge : ClockEdge := .posedge
  reset : Option String := none
  /-- Polarity of the asynchronous reset event (§9.4.2).  `false` is the
      active-low form (`negedge`); `true` is the active-high form
      (`posedge`). -/
  resetHigh : Bool := false
  body : PStmt
  style : EdgeStyle := .alwaysFF
deriving Repr, Inhabited

structure CoreMemEvent where
  signal : String
  edge : PEventEdge := .any
deriving Repr, Inhabited

inductive CoreMemProc where
  | edge (p : CoreMemEdge)
  | assign (target : PLhs) (value : PExpr)
  | primitive (op : String) (target : PLhs) (inputs : List PExpr)
  | initial (body : PStmt)
  /-- An `always_comb` body runs once at time zero and is reactivated when a
      value in its implicit sensitivity set changes.  The retained `PStmt`
      stays source-shaped; this route does not lower it to `Process2`. -/
  | comb (body : PStmt)
  /-- A plain `always @*` waits for a raw read change before activation.
      Its source body remains a `PStmt`; the memory route does not lower it
      into a clocked or combinational surrogate. -/
  | implicit (body : PStmt)
  /-- Plain `always` event list, retained source-shaped until publication. -/
  | event (events : List CoreMemEvent) (body : PStmt)
  /-- A level-sensitive `always_latch`; its source node uses the exact
      implicit-sensitivity executor while remaining distinct in the AST. -/
  | latch (body : PStmt)
  | unsupported (kind text : String)
deriving Repr, Inhabited

/-- One open scheduling proof obligation of an instantiated canonical-E design
(owner ruling 2026-11-29: a scheduling race is a proof obligation plus a loud
status, never a load-time refusal).  `kind` is the retained check's refusal
kind, `signal` the offending signal, `message` the clause-bearing explanation. -/
structure CoreMemScheduleObligation where
  kind : String
  signal : String
  message : String
  /-- The two processes (indices in `CoreMemDesign.processes`) and the region of the
  pair (issue 13 round 5). -/
  first : Nat := 0
  second : Nat := 0
  /-- Optional source-shaped actor labels.  Declaration initializers are not executable
      processes, so their pair identity is carried here instead of pretending that an
      out-of-range process index names one. -/
  firstLabel : String := ""
  secondLabel : String := ""
  region : String := ""
deriving Repr, BEq, DecidableEq, Inhabited

structure CoreMemDesign where
  name : String
  env : IEnv
  /-- Command-line plus-arguments supplied to system functions such as
      `$test$plusargs` (§20.2.2).  The host must provide this explicitly. -/
  plusargs : List String := []
  /-- Element widths for the retained source declarations.  `instExpr2`
      needs this table to lower a packed bit select; keeping it beside the
      source-shaped design avoids manufacturing a second declaration view. -/
  elems : List (String × Nat)
  scalar : Elab
  scalarEdge : Elab1
  memories : Array CoreMemDecl
  aggregates : Array CoreMemAggDecl := #[]
  processes : Array CoreMemProc
  /-- Parser-retained literal `$readmemh` metadata; no host file is read. -/
  readmemh : List PReadmemh := []
  /--
  Instantiated scalar continuous-assignment expressions, aligned with
  `processes`.  These are a derived cache only: the source `PExpr` remains in
  every `CoreMemProc`, and expressions which read native memory continue
  through `evalExpr` below.  Keeping this cache on the design avoids running
  the parameter-width elaborator once per time-zero settle pass.
  -/
  compiledAssigns : Array (Option Expr2) := #[]
  /--
  Instantiated pure raw-sensitivity expressions, aligned with `processes`.
  Memory and function-call reads stay absent so their source-shaped evaluator
  remains the authority for stateful reads.
  -/
  compiledCombReads : Array (Option (List Expr2)) := #[]
  /-- Pure raw-read expressions for retained plain `always @*` bodies. -/
  compiledImplicitReads : Array (Option (List Expr2)) := #[]
  /-- Module nets with several full-width equal-strength continuous drivers.
      The source-shaped assignment nodes stay in `processes`; this list only
      records where the §6.6 resolver is applied while those nodes settle. -/
  resolvedNets : List String := []
  /-- Source-shaped declaration initializers whose value depends on the
      initial state.  They execute in declaration order before retained
      `initial` processes (§6.8), without lowering the declaration node. -/
  declInitializers : List (String × PExpr × Nat) := []
  /-- The instantiated design has a clock in the parser-tree driver closure
      of a blocking write.  Such designs use the Active-before-NBA pass. -/
  regionOrderGuard : Bool := false
  /-- Open scheduling obligations recorded at instantiation
      (`coreMemScheduleObligations`: one per open-order pair outside the
      exemptions E1-E3).  An empty list does NOT claim schedule independence:
      the exemptions are argued, not yet theorems.
      `CoreMemDesign.scheduleStatus` renders the status. -/
  scheduleObligations : List CoreMemScheduleObligation := []
  /-- Parser-retained names for statically flattened unpacked memory cells.
      This metadata distinguishes source memory cells from generated packed
      array elements, whose ordinary scalar bit-select semantics must remain
      unchanged. -/
  cellRefs : List PCellRef := []
deriving Inhabited

def CoreMemScheduleObligation.render (o : CoreMemScheduleObligation) : String :=
  s!"{o.kind}, {o.signal} ({o.message})"

/-- The schedule-independence status of an instantiated design.  It is never
"established": no theorem in this library proves schedule independence of a
whole instantiated canonical-E design yet, so every value says "not
established" and names what is known.  Results computed by the executor are
about the executor's order until the obligation is discharged. -/
def CoreMemDesign.scheduleStatus (E : CoreMemDesign) : String :=
  match E.scheduleObligations with
  | [] =>
      "schedule independence: not established: no obligation (no open-order pair outside the exemptions E1-E3; not a proof); results follow canonical E's order"
  | os =>
      -- Bounded: counts by label and the first three pairs of each (signal and the two
      -- process indices); the full list is `scheduleStatusFull` (runner: --obligations).
      let kinds := (os.map (·.kind)).eraseDups
      let actor := fun (label : String) (index : Nat) =>
        if label == "" then toString index else label
      let part := fun (k : String) =>
        let ks := os.filter (·.kind == k)
        let shown := (ks.take 3).map fun o =>
          s!"{o.signal} {actor o.firstLabel o.first}/{actor o.secondLabel o.second}"
        s!"{k} x{ks.length} ({", ".intercalate shown}{if ks.length > 3 then ", ..." else ""})"
      "schedule independence: not established: " ++ "; ".intercalate (kinds.map part) ++
        s!"; {os.length} obligations in all" ++
        (if os.any (·.region == "cap") then
          "; the round cap was hit: every pair among the processes still pending is listed as Schedule:order-open"
         else "") ++
        (if os.any (·.region == "unread") then
          "; a process the analyser cannot read is paired with every other process as Schedule:order-open"
         else "") ++ "; results follow canonical E's order"

/-- The full status: every obligation with its message (unbounded; the runner
prints it only on request). -/
def CoreMemDesign.scheduleStatusFull (E : CoreMemDesign) : String :=
  match E.scheduleObligations with
  | [] =>
      "schedule independence: not established: no obligation (no open-order pair outside the exemptions E1-E3; not a proof); results follow canonical E's order"
  | os =>
      "schedule independence: not established: " ++
        "; ".intercalate (os.map CoreMemScheduleObligation.render)

/-- Install the simulator's explicit plus-argument environment on a design.
    This keeps `$test$plusargs` dependent on an input chosen by the caller,
    rather than on an ambient process or a fixed simulator result. -/
def CoreMemDesign.withPlusargs (E : CoreMemDesign) (plusargs : List String) : CoreMemDesign :=
  { E with plusargs }

/-! A structural admission predicate for the canonical memory family.  This is
not a scalar `Design2` coercion: memory declarations remain source-shaped
`MemShape`s, and the process check is deliberately only an admission check.
Equation tactics must add their own memory-aware obligations before claiming a
settled result. -/
/-! System-task classification is shared by the structural guard, every
statement executor, and the initial-process scan.  Ingest2 appends
`:arguments` to a retained task kind, so classification accepts the exact task
name and that suffix while rejecting similarly prefixed names. -/
inductive SimulationTaskClass where
  | severity
  | terminate
  | other
deriving Repr, BEq, DecidableEq, Inhabited

def simulationTaskName (kind task : String) : Bool :=
  kind == "SysCall:" ++ task || kind == "SysCall:" ++ task ++ ":arguments"

/-! IEEE 1800-2023 §§20.10 and 21.2.  Diagnostic tasks have no design-state
effect.  `$fatal`, `$finish`, and `$stop` terminate the simulation when reached
and therefore remain a named non-value result. -/
def classifySimulationTask (kind : String) : SimulationTaskClass :=
  if simulationTaskName kind "$display" || simulationTaskName kind "$write" ||
      simulationTaskName kind "$info" || simulationTaskName kind "$warning" ||
      simulationTaskName kind "$error" then
    .severity
  else if simulationTaskName kind "$fatal" || simulationTaskName kind "$finish" ||
      simulationTaskName kind "$stop" then
    .terminate
  else
    .other

def isSimulationSeverityTask (kind : String) : Bool :=
  classifySimulationTask kind == .severity

def isSimulationTerminationTask (kind : String) : Bool :=
  classifySimulationTask kind == .terminate

def simulationTaskTerminationMessage (kind text : String) : String :=
  s!"SimulationTerminated:{kind}: {text}"

mutual

/-- Status emitted by the ordinary route when a design retains simulation-only
severity nodes. The diagnostic stream is outside `CoreMemState`. -/
def severityStmt : PStmt → Bool
  | .unsupported kind _ => isSimulationSeverityTask kind
  | .ifStmt _ yes no => severityStmt yes || severityStmtOpt no
  | .block body => severityStmtList body
  | .forLoop _ _ _ _ body => severityStmt body
  | .caseStmt _ items d _ _ => severityCaseItems items || severityStmtOpt d
  | _ => false
termination_by structural stmt => stmt

def severityStmtList : List PStmt → Bool
  | [] => false
  | stmt :: rest => severityStmt stmt || severityStmtList rest
termination_by structural stmts => stmts

def severityStmtOpt : Option PStmt → Bool
  | none => false
  | some stmt => severityStmt stmt
termination_by structural stmt? => stmt?

def severityCaseItems : List (List PExpr × PStmt) → Bool
  | [] => false
  | (_, body) :: rest => severityStmt body || severityCaseItems rest
termination_by structural items => items

end
def severityProc : CoreMemProc → Bool
  | .edge p => severityStmt p.body
  | .comb body | .implicit body | .latch body | .initial body => severityStmt body
  | .event _ body => severityStmt body
  | _ => false

def CoreMemDesign.simulationSeverityStatus (d : CoreMemDesign) : Option String :=
  if d.processes.toList.any severityProc then
    some "STATUS simulation-only severity checks present (IEEE 1800-2023 §20.10)"
  else none

def coreMemSupportedB : List CoreMemProc → Bool
  | [] => true
  | .unsupported kind _ :: rest =>
      match classifySimulationTask kind with
      | .severity | .terminate => coreMemSupportedB rest
      | .other => false
  | _ :: rest => coreMemSupportedB rest

def coreMemNamesUniqueB : List String → Bool
  | [] => true
  | n :: rest => (!rest.contains n) && coreMemNamesUniqueB rest

def CoreMemDesign.Structure (d : CoreMemDesign) : Prop :=
  coreMemNamesUniqueB (d.memories.toList.map (fun m => m.source.name)) = true ∧
    coreMemSupportedB d.processes.toList = true

/-! The first equation gate is intentionally conservative: it admits only the
source-shaped continuous assignments whose scalar or one-rank memory target is
already represented by `CoreMemDesign.settleAssign`.  Clocked and procedural
equations remain loud until their memory-aware equation theorem is added. -/
def coreMemEquationB : List CoreMemProc → Bool
  | [] => true
  | .assign (.ident _) _ :: rest => coreMemEquationB rest
  | .assign (.bitSel _ _) _ :: rest => coreMemEquationB rest
  | .assign (.partSel _ _ _) _ :: rest => coreMemEquationB rest
  | .assign (.arrayPart _ [] .range _ _) _ :: rest => coreMemEquationB rest
  | .assign (.arrayPart _ [] .up _ _) _ :: rest => coreMemEquationB rest
  | .assign (.arrayPart _ [] .down _ _) _ :: rest => coreMemEquationB rest
  | .assign (.arrayElem _ []) (.arrayElem _ []) :: rest => coreMemEquationB rest
  | .assign (.arrayElem _ [_]) _ :: rest => coreMemEquationB rest
  | .assign (.arrayBitSel _ [_] _) _ :: rest => coreMemEquationB rest
  | _ => false

def CoreMemDesign.EquationGate (d : CoreMemDesign) : Prop :=
  CoreMemDesign.Structure d ∧ coreMemEquationB d.processes.toList = true

instance : DecidablePred CoreMemDesign.Structure := fun d => by
  unfold CoreMemDesign.Structure
  infer_instance

instance : DecidablePred CoreMemDesign.EquationGate := fun d => by
  unfold CoreMemDesign.EquationGate
  infer_instance

structure CoreMemState where
  scalar : Store
  /-- Data-backed scalar values, indexed by the flat declaration ordinal.
      The canonical `Store` view is rebuilt from this array after each
      source-shaped update, so sequential assignments do not form a chain of
      `Store.set` closures. -/
  scalarCache : Array Val
  memory : MemState
  aggregates : AggStore

/-! The scalar E store is a function for compatibility with canonical E.  The
    cache is the state representation; this direct view avoids rebuilding a
    `Store.set` closure chain when a source-shaped hierarchy assigns several
    scalar outputs during one settle pass. -/
def CoreMemDesign.scalarStore (E : CoreMemDesign) (cache : Array Val) : Store :=
  fun x =>
    match x.path with
    | [] =>
        match cache[x.decl]? with
        | some v => v
        | none => E.scalar.initStore x
    | _ => E.scalar.initStore x

def CoreMemDesign.scalarCacheOf (E : CoreMemDesign) (s : Store) : Array Val :=
  Array.ofFn (n := E.scalar.decls.size) fun i => s { decl := i.val }

def CoreMemDesign.setScalarState (E : CoreMemDesign) (st : CoreMemState)
    (name : String) (v : LVec) : CoreMemState :=
  match E.scalar.resolve name with
  | some x =>
      let cache := st.scalarCache.set! x.decl (Val.ofLVec (st.scalar x).ty v)
      { st with scalar := E.scalarStore cache, scalarCache := cache }
  | none => st

def CoreMemDesign.normalizeScalar (E : CoreMemDesign) (st : CoreMemState)
    (s : Store) : CoreMemState :=
  let cache := E.scalarCacheOf s
  { st with scalar := E.scalarStore cache, scalarCache := cache }

/-! A threaded view is the authoritative name-facing image while one source
body settles.  Materializing it back into a flat `Store` at process
boundaries preserves the E store meaning but avoids an ever-growing chain of
`Store.set` closures after many scalar assignments. -/
def CoreMemDesign.storeFromView (E : CoreMemDesign) (view : SvState) : Store :=
  fun x =>
    match E.scalar.declOf x with
    | some dc =>
        let fallback := if dc.isNet then LVec.replicate dc.width .lz else LVec.xVec dc.width
        Val.ofLVec (VType.ofDecl dc) ((SvState.lookup view dc.name).getD fallback)
    | none => default

def CoreMemDesign.compactScalar (E : CoreMemDesign) (st : CoreMemState) (view : SvState) :
    CoreMemState :=
  if E.scalar.view st.scalar = view then
    st
  else
    let cache := E.scalarCacheOf (E.storeFromView view)
    { st with scalar := E.scalarStore cache, scalarCache := cache }

def CoreMemDesign.resetResolvedNets (E : CoreMemDesign) (st : CoreMemState) : CoreMemState :=
  E.resolvedNets.foldl (fun acc name =>
    match E.scalar.resolve name with
    | some x =>
        match E.scalar.declOf x with
        | some dc => E.setScalarState acc name (LVec.replicate dc.width .lz)
        | none => acc
    | none => acc) st

theorem CoreMemDesign.compactScalar_of_view_eq
    (E : CoreMemDesign) (st : CoreMemState) (view : SvState)
    (h : E.scalar.view st.scalar = view) :
    E.compactScalar st view = st := by
  simp [CoreMemDesign.compactScalar, h]

def CoreMemDesign.initial (E : CoreMemDesign) : CoreMemState :=
  let cache := E.scalarCacheOf E.scalar.initStore
  { scalar := E.scalarStore cache
    scalarCache := cache
    memory := MemState.ofShapes (E.memories.toList.map CoreMemDecl.shape)
    aggregates := AggStore.ofCells (E.aggregates.toList.map fun d =>
      (d.id, { ty := d.ty, value := .unknown d.ty })) }

def CoreMemDesign.scalarAssignInputsOnly (E : CoreMemDesign) : Bool :=
  E.memories.isEmpty && E.processes.toList.all fun p =>
    match p with
    | .assign (.ident _) (.ident n) =>
        match E.scalar.resolve n with
        | some x => (E.scalar.declOf x).map (·.isInput) |>.getD false
        | none => false
    | _ => false

def CoreMemDesign.memDecl? (E : CoreMemDesign) (name : String) : Option CoreMemDecl :=
  E.memories.toList.find? (fun d => d.source.name == name)

def CoreMemDesign.aggregateDecl? (E : CoreMemDesign) (name : String) : Option CoreMemAggDecl :=
  E.aggregates.toList.find? (fun d => d.source.name == name)

def CoreMemDesign.scalarWidth? (E : CoreMemDesign) (name : String) : Option Nat :=
  match E.scalar.resolve name with
  | some x => (E.scalar.declOf x).map Decl.width
  | none => none

def CoreMemDesign.scalarE (E : CoreMemDesign) : Elab1 := E.scalarEdge

def CoreMemDesign.hasImplicit (E : CoreMemDesign) : Bool :=
  E.processes.toList.any fun p =>
    match p with
    | .implicit _ => true
    | _ => false

def CoreMemDesign.hasComb (E : CoreMemDesign) : Bool :=
  E.processes.toList.any fun p =>
    match p with
    | .comb _ | .latch _ => true
    | _ => false

def coreMemExactSelect (env : IEnv) : PExpr → PExpr
  | .bitSel base idx =>
      match evalConstInt env idx with
      | .ok i => .bitSel base (.int i)
      | .error _ => .bitSel base idx
  | e => e

def CoreMemDesign.compileAssigns (E : CoreMemDesign) : Array (Option Expr2) :=
  E.processes.map fun p =>
    match p with
    | .assign (.ident name) value =>
        match E.scalarWidth? name with
        | some width =>
            let value := if E.env.exactLoops then coreMemExactSelect E.env value else value
            some (fitAssignExpr2 E.env E.elems (some width) value)
        | none => none
    | _ => none

def coreMemTypeWidth (env : IEnv) (ty : PType) : Except String Nat :=
  match closeTypeCalls env ty with
  | .error e => .error e
  | .ok ty' => if env.exactLoops then ty'.widthExact env else ty'.width env

def coreMemGenvarSeq (env : IEnv) (g : String) (bound step : PExpr)
    (iterFuel : Nat) (i0 : Int) : Res (List Int) :=
  if env.exactLoops then genvarSeqExactStep env g bound step iterFuel i0
  else genvarSeqStep env g bound step iterFuel i0

def instScalarDecl1 (env : IEnv) (pd : PDecl) : Res (Option Decl) :=
  if pd.aggregate?.isSome || !pd.unpackedDims.isEmpty then
    .ok none
  else
    match closeTypeCalls env pd.type with
    | .error e => .unsupported s!"decl '{pd.name}': {e}"
    | .ok ty => match coreMemTypeWidth env ty with
    | .error e => .unsupported s!"decl '{pd.name}': {e}"
    | .ok w =>
        match pd.init with
        | none =>
            let dc : Decl :=
              { name := pd.name, width := w, isSigned := pd.isSigned,
                isNet := pd.isNet, twoState := pd.twoState,
                isInput := pd.isInput, isOutput := pd.isOutput,
                -- IEEE 1800-2023 §6.6: an undriven four-state net reads z
                -- at time zero.  This also covers output-wire ports admitted
                -- as a single generated driver; the retained declaration is
                -- still a net and must not inherit the variable x start.
                init := if pd.isNet then some (LVec.replicate w .lz) else none }
            .ok (some dc)
        | some init =>
            match instExpr env (some w) init with
            | .lit v =>
                let dc : Decl :=
                  { name := pd.name, width := w, isSigned := pd.isSigned,
                    isNet := pd.isNet, twoState := pd.twoState,
                    isInput := pd.isInput, isOutput := pd.isOutput, init := some v }
                .ok (some dc)
            | _ =>
                -- Match the scalar declaration route: an INT-class constant
                -- such as `logic [1:0] value = -1` is context-sized at the
                -- declaration width (§6.8, §11.8).  Signal-dependent
                -- initializers remain a loud refusal.
                match evalConstInt env init with
                | .ok v =>
                    let dc : Decl :=
                      { name := pd.name, width := w, isSigned := pd.isSigned,
                        isNet := pd.isNet, twoState := pd.twoState,
                        isInput := pd.isInput, isOutput := pd.isOutput,
                        init := some (LVec.ofInt w v) }
                    .ok (some dc)
                | .error _ =>
                    let dc : Decl :=
                      { name := pd.name, width := w, isSigned := pd.isSigned,
                        isNet := pd.isNet, twoState := pd.twoState,
                        isInput := pd.isInput, isOutput := pd.isOutput, init := none }
                    .ok (some dc)

mutual

def pexprReferencesName (names : List String) : PExpr → Bool
  | .ident name => names.contains name
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a =>
      pexprReferencesName names a
  | .binary _ a b => pexprReferencesName names a || pexprReferencesName names b
  | .ternary c a b => pexprReferencesName names c ||
      pexprReferencesName names a || pexprReferencesName names b
  | .bitSel a b | .repl a b => pexprReferencesName names a ||
      pexprReferencesName names b
  | .partSel a b c => pexprReferencesName names a ||
      pexprReferencesName names b || pexprReferencesName names c
  | .concat xs | .functionCall _ xs => pexprReferencesNameList names xs
  | .arrayElem _ indices => pexprReferencesNameList names indices
  | .arrayPart _ indices _ a b => pexprReferencesNameList names indices ||
      pexprReferencesName names a || pexprReferencesName names b
  | .aggregateMember .. => false
  | .packageAggElem _ _ index => pexprReferencesName names index
  | .lit _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .fill _ | .typeBits .. | .unsupported .. => false
def pexprReferencesNameList (names : List String) : List PExpr → Bool
  | [] => false
  | x :: xs => pexprReferencesName names x || pexprReferencesNameList names xs

end


def buildScalarDecls1 (env : IEnv) : List PDecl → Res (List Decl)
  | [] => .ok []
  | pd :: rest => do
      let dc? ← instScalarDecl1 env pd
      let rest' ← buildScalarDecls1
        (match dc? with
         | some dc => { env with widths := (pd.name, dc.width) :: env.widths }
         | none => env) rest
      match dc? with
      | some dc => .ok (dc :: rest')
      | none => .ok rest'

def coreMemDeclInitializers (env : IEnv) : List PDecl → Res (List (String × PExpr × Nat))
  | [] => .ok []
  | pd :: rest => do
      let tail ← coreMemDeclInitializers env rest
      match pd.init, coreMemTypeWidth env pd.type with
      | some init, .ok width =>
          match instExpr env (some width) init with
          | .lit _ =>
              -- A memory initializer is a whole aggregate.  Keep even a
              -- literal here so the native MemState route can split it into
              -- cells at time zero (§6.21, §10.9.1).  Scalar declarations keep
              -- the old literal-in-Decl path.
              if pd.unpackedDims.isEmpty then .ok tail
              else .ok ((pd.name, init, width) :: tail)
          | _ => .ok ((pd.name, init, width) :: tail)
      | _, _ => .ok tail

def coreMemSignalInitializerDeclName (inputNames : List String) :
    List PDecl → Option String
  | [] => none
  | pd :: rest =>
      match pd.init with
      | some expr =>
          if pexprReferencesName inputNames expr then some pd.name
          else coreMemSignalInitializerDeclName inputNames rest
      | none => coreMemSignalInitializerDeclName inputNames rest

def buildMemDecls1 (env : IEnv) : List PDecl → Nat → Res (List CoreMemDecl)
  | [], _ => .ok []
  | pd :: rest, ordinal => do
      let tail ← buildMemDecls1 env rest (ordinal + 1)
      match pd.memShapeWithId? env ({ decl := ordinal } : MemId) with
      | .error e => .unsupported e
      | .ok none => .ok tail
      | .ok (some shape) => .ok ({ source := pd, shape } :: tail)

def coreMemMemoryWidths1 (env : IEnv) : List PDecl → Nat → Res (List (String × Nat))
  | [], _ => .ok []
  | pd :: rest, ordinal => do
      let tail ← coreMemMemoryWidths1 env rest (ordinal + 1)
      match pd.memShapeWithId? env ({ decl := ordinal } : MemId) with
      | .error e => .unsupported e
      | .ok none => .ok tail
      | .ok (some shape) => .ok ((shape.name, shape.elemWidth) :: tail)

def buildAggDecls1 (env : IEnv) : List PDecl → Nat → Res (List CoreMemAggDecl)
  | [], _ => .ok []
  | pd :: rest, ordinal => do
      let tail ← buildAggDecls1 env rest (ordinal + 1)
      match pd.aggregate? with
      | none => .ok tail
      | some _ => do
          let ty ← match LeanModels.Sv.Kernel.PDecl.aggregateType? env pd with
            | .ok ty => .ok ty
            | .error msg => .unsupported msg
          .ok ({ source := pd, ty, id := { decl := ordinal } } :: tail)

def CoreMemProc.ofPProcess : PProcess → CoreMemProc
  | .alwaysFF clock body => .edge { clock, body, style := .alwaysFF }
  | .alwaysFFNegedge clock body => .edge { clock, edge := .negedge, body, style := .alwaysFF }
  | .alwaysPlain clock body => .edge { clock, body, style := .alwaysPlain }
  | .alwaysFFR clock reset body high =>
      .edge { clock, reset := some reset, resetHigh := high, body, style := .alwaysFF }
  | .assign target value => .assign (.ident target) value
  | .assignL target value => .assign target value
  | .alwaysComb body => .comb body
  | .alwaysLatch body => .latch body
  | .alwaysImplicit body => .implicit body
  | .alwaysEvent events body => .event (events.map fun e => { signal := e.signal, edge := e.edge }) body
  | .initial body => .initial body
  | .unsupported kind text => .unsupported kind text

/-! Initial elaboration checks are source-shaped `initial` parser nodes, but
their only observable effect is the diagnostic on a failed parameter point.
Reuse Param2's exact constant-check admission in canonical E and turn a
passing check into the same inert empty process used by the scalar E view.
Runtime initial bodies are retained for the explicit time-zero executor;
unsupported statements still refuse from `initialState` with their own clause
message rather than being executed as ordinary cycle-time statements. -/
def CoreMemProc.ofPProcessAt (env : IEnv) : PProcess → CoreMemProc
  | .initial body =>
      match initialCheckAdmits env body with
      | .ok () => .comb (.block [])
      | .error _ => .initial body
  | p => CoreMemProc.ofPProcess p

def CoreMemProc.ofPPrimitive (p : PPrimitive) : CoreMemProc :=
  .primitive p.op p.target p.inputs

def coreMemEventEdge : PEventEdge → ClockEdge → Bool
  | .any, _ => true
  | .posedge, _ => true
  | .negedge, _ => true
  | .both, _ => true

def coreMemEventFires (old new : SvState) (e : CoreMemEvent) : Bool :=
  match e.edge with
  | .any => SvState.lookup old e.signal != SvState.lookup new e.signal
  | .posedge => isPosedge (SvState.bit0 old e.signal) (SvState.bit0 new e.signal)
  | .negedge => isNegedge (SvState.bit0 old e.signal) (SvState.bit0 new e.signal)
  -- `edge`: a posedge or a negedge of the LSB (IEEE 1800-2023 §9.4.2, Table 9-2).
  | .both => isPosedge (SvState.bit0 old e.signal) (SvState.bit0 new e.signal) ||
      isNegedge (SvState.bit0 old e.signal) (SvState.bit0 new e.signal)

def coreMemEventsFire (old new : SvState) : List CoreMemEvent → Bool
  | [] => false
  | e :: rest => coreMemEventFires old new e || coreMemEventsFire old new rest

/-! Canonical E's one-slot transition compares the slot's starting view with
the settled pre-edge view.  IEEE 1800-2023 §§4.4 and 9.4.2 instead schedule a
new active pass when an NBA changes a clock or asynchronous reset.  Until the
event-queue transport is modelled, refuse those source-shaped events unless
their signal is a top-level input port. -/

def coreMemInputPortB (d : PDesign) (name : String) : Bool :=
  d.decls.any (fun pd => pd.name == name && pd.isInput)

/-! A single source-shaped process activation may issue several updates to the
same signal.  In the NBA region each assignment is a distinct update event
(IEEE 1800-2023 §4.6), and blocking assignments expose each intermediate
value immediately (§10.4.1).  The canonical E pass currently commits an
activation as one retained state transition, so it cannot preserve an edge
that occurs between two writes.  Refuse the syntactic sufficient shape: an
edge source (clock or asynchronous-reset signal) is written at least twice
in any one retained process body.  This is deliberately conservative across
branches; proving that two writes are mutually exclusive belongs to the
event-queue scheduler, not this admission check.
-/

mutual

def coreMemStmtWrites : PStmt → List String
  | .localDecl name _ _ => [name]
  | .automaticDecl _ _ _ => []
  | .blockingAssign name _ | .nbaAssign name _ => [name]
  | .ifStmt _ yes none => coreMemStmtWrites yes
  | .ifStmt _ yes (some no) => coreMemStmtWrites yes ++ coreMemStmtWrites no
  | .block body => coreMemStmtWritesList body
  | .forLoop _ _ _ _ body => coreMemStmtWrites body
  | .blockingAssignL target _ | .nbaAssignL target _ => [target.name]
  | .caseStmt _ items none _ _ => coreMemCaseWrites items
  | .caseStmt _ items (some defaultBody) _ _ =>
      coreMemCaseWrites items ++ coreMemStmtWrites defaultBody
  | .unsupported _ _ => []

def coreMemStmtWritesList : List PStmt → List String
  | [] => []
  | stmt :: rest => coreMemStmtWrites stmt ++ coreMemStmtWritesList rest

def coreMemCaseWrites : List (List PExpr × PStmt) → List String
  | [] => []
  | item :: rest => coreMemStmtWrites item.2 ++ coreMemCaseWrites rest

def coreMemStmtBlockingWrites : PStmt → List String
  | .localDecl name _ _ => [name]
  | .automaticDecl _ _ _ => []
  | .blockingAssign name _ => [name]
  | .nbaAssign _ _ => []
  | .ifStmt _ yes none => coreMemStmtBlockingWrites yes
  | .ifStmt _ yes (some no) =>
      coreMemStmtBlockingWrites yes ++ coreMemStmtBlockingWrites no
  | .block body => coreMemStmtBlockingWritesList body
  | .forLoop _ _ _ _ body => coreMemStmtBlockingWrites body
  | .blockingAssignL target _ => [target.name]
  | .nbaAssignL _ _ => []
  | .caseStmt _ items none _ _ => coreMemCaseBlockingWrites items
  | .caseStmt _ items (some defaultBody) _ _ =>
      coreMemCaseBlockingWrites items ++ coreMemStmtBlockingWrites defaultBody
  | .unsupported _ _ => []

def coreMemStmtBlockingWritesList : List PStmt → List String
  | [] => []
  | stmt :: rest =>
      coreMemStmtBlockingWrites stmt ++ coreMemStmtBlockingWritesList rest

def coreMemCaseBlockingWrites : List (List PExpr × PStmt) → List String
  | [] => []
  | item :: rest =>
      coreMemStmtBlockingWrites item.2 ++ coreMemCaseBlockingWrites rest

end

/-! The primitive-startup check needs a slightly narrower write walk than the
   scheduler checks above.  A source-shaped `if` whose condition is already a
   literal constant has only one executable arm (§12.4); retaining a write in
   the other arm would turn a dead assignment into a time-zero primitive-input
   violation.  This is deliberately only constant folding.  Conditions that
   mention a signal, parameter, x/z, or any other unsupported expression keep
   both arms so the admission check remains conservative. -/

def coreMemConstTruth? (e : PExpr) : Option Bool :=
  match evalInt ({} : IEnv) e with
  | .ok v => some (v != 0)
  | .error _ => none

#guard coreMemConstTruth? (.lit (LVec.lit "0")) == some false
#guard coreMemConstTruth? (.lit (LVec.lit "1")) == some true
#guard coreMemConstTruth? (.lit (LVec.lit "x")) == none

mutual

def coreMemStmtBlockingWritesExecutable : PStmt → List String
  | .localDecl name _ _ => [name]
  | .automaticDecl _ _ _ => []
  | .blockingAssign name _ => [name]
  | .nbaAssign _ _ => []
  | .ifStmt cond yes none =>
      match coreMemConstTruth? cond with
      | some true => coreMemStmtBlockingWritesExecutable yes
      | some false => []
      | none => coreMemStmtBlockingWritesExecutable yes
  | .ifStmt cond yes (some no) =>
      match coreMemConstTruth? cond with
      | some true => coreMemStmtBlockingWritesExecutable yes
      | some false => coreMemStmtBlockingWritesExecutable no
      | none =>
          coreMemStmtBlockingWritesExecutable yes ++
            coreMemStmtBlockingWritesExecutable no
  | .block body => coreMemStmtBlockingWritesExecutableList body
  | .forLoop _ _ _ _ body => coreMemStmtBlockingWritesExecutable body
  | .blockingAssignL target _ => [target.name]
  | .nbaAssignL _ _ => []
  | .caseStmt _ items none _ _ => coreMemCaseBlockingWritesExecutable items
  | .caseStmt _ items (some defaultBody) _ _ =>
      coreMemCaseBlockingWritesExecutable items ++
        coreMemStmtBlockingWritesExecutable defaultBody
  | .unsupported _ _ => []

def coreMemStmtBlockingWritesExecutableList : List PStmt → List String
  | [] => []
  | stmt :: rest =>
      coreMemStmtBlockingWritesExecutable stmt ++
        coreMemStmtBlockingWritesExecutableList rest

def coreMemCaseBlockingWritesExecutable : List (List PExpr × PStmt) → List String
  | [] => []
  | item :: rest =>
      coreMemStmtBlockingWritesExecutable item.2 ++
        coreMemCaseBlockingWritesExecutable rest

end

def coreMemProcWrites : PProcess → List String
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body
  | .alwaysEvent _ body
  | .alwaysFFR _ _ body _ | .initial body => coreMemStmtWrites body
  | .assign _ _ | .assignL _ _ | .unsupported _ _ => []

def coreMemProcBlockingWrites : PProcess → List String
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body
  | .alwaysEvent _ body
  | .alwaysFFR _ _ body _ | .initial body => coreMemStmtBlockingWrites body
  | .assign _ _ | .assignL _ _ | .unsupported _ _ => []

mutual
def coreMemStmtWriteLhss : PStmt → List PLhs
  | .blockingAssign name _ | .nbaAssign name _ => [.ident name]
  | .blockingAssignL target _ | .nbaAssignL target _ => [target]
  | .localDecl name _ _ => [.ident name]
  | .automaticDecl _ _ _ => []
  | .ifStmt _ yes none => coreMemStmtWriteLhss yes
  | .ifStmt _ yes (some no) => coreMemStmtWriteLhss yes ++ coreMemStmtWriteLhss no
  | .block body => coreMemStmtWriteLhssList body
  | .forLoop _ _ _ _ body => coreMemStmtWriteLhss body
  | .caseStmt _ items none _ _ => coreMemCaseWriteLhss items
  | .caseStmt _ items (some defaultBody) _ _ =>
      coreMemCaseWriteLhss items ++ coreMemStmtWriteLhss defaultBody
  | .unsupported _ _ => []

def coreMemStmtWriteLhssList : List PStmt → List PLhs
  | [] => []
  | stmt :: rest => coreMemStmtWriteLhss stmt ++ coreMemStmtWriteLhssList rest

def coreMemCaseWriteLhss : List (List PExpr × PStmt) → List PLhs
  | [] => []
  | item :: rest => coreMemStmtWriteLhss item.2 ++ coreMemCaseWriteLhss rest
end

def coreMemProcWriteLhss : PProcess → List PLhs
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body
  | .alwaysEvent _ body | .alwaysFFR _ _ body _ | .initial body =>
      coreMemStmtWriteLhss body
  | .assign target _ => [.ident target]
  | .assignL target _ => [target]
  | .unsupported _ _ => []

def coreMemLhsRoot : PLhs → String
  | .ident name | .bitSel name _ | .partSel name _ _ | .arrayElem name _
  | .arrayBitSel name _ _ | .arrayPart name _ .. | .aggregateMember name _ => name
  | .concat _ => ""

def coreMemArrayIndicesMayOverlap : List PExpr → List PExpr → Bool
  | [], [] => true
  | left :: leftRest, right :: rightRest =>
      match left, right with
      | .int leftValue, .int rightValue =>
          leftValue == rightValue && coreMemArrayIndicesMayOverlap leftRest rightRest
      | _, _ => true
  | _, _ => true

mutual
/-- The atoms of an assignment target.  Recursion is structural, so the kernel reduces it on a closed target. -/
def coreMemLhsParts : PLhs → List PLhs
  | .concat parts => coreMemLhsPartsList parts
  | lhs => [lhs]
termination_by structural lhs => lhs

def coreMemLhsPartsList : List PLhs → List PLhs
  | [] => []
  | part :: rest => coreMemLhsParts part ++ coreMemLhsPartsList rest
termination_by structural parts => parts
end

theorem coreMemLhsPartsList_eq_flatMap (parts : List PLhs) :
    coreMemLhsPartsList parts = parts.flatMap coreMemLhsParts := by
  induction parts with
  | nil => simp only [coreMemLhsPartsList, List.flatMap_nil]
  | cons part rest ih => simp only [coreMemLhsPartsList, List.flatMap_cons, ih]

theorem coreMemLhsParts_concat (parts : List PLhs) :
    coreMemLhsParts (.concat parts) = parts.flatMap coreMemLhsParts := by
  simp only [coreMemLhsParts, coreMemLhsPartsList_eq_flatMap]

def coreMemLhsMayOverlapAtom (lhs rhs : PLhs) : Bool :=
  match lhs, rhs with
  | .ident left, .ident right => left == right
  | .ident left, .bitSel right _ | .ident left, .partSel right _ _
  | .ident left, .arrayElem right _ | .ident left, .arrayPart right _ ..
  | .ident left, .arrayBitSel right _ _ | .ident left, .aggregateMember right _ => left == right
  | .bitSel left (.int index), .bitSel right (.int otherIndex) =>
      left == right && index == otherIndex
  | .bitSel left _, .bitSel right _ => left == right
  | .bitSel left _, .ident right | .bitSel left _, .partSel right _ _
  | .bitSel left _, .arrayElem right _ | .bitSel left _, .arrayPart right _ ..
  | .bitSel left _, .arrayBitSel right _ _ | .bitSel left _, .aggregateMember right _ => left == right
  | .partSel left _ _, .partSel right _ _ | .partSel left _ _, .ident right
  | .partSel left _ _, .bitSel right _ | .partSel left _ _, .arrayElem right _
  | .partSel left _ _, .arrayBitSel right _ _
  | .partSel left _ _, .arrayPart right _ .. | .partSel left _ _, .aggregateMember right _ =>
      left == right
  | .arrayElem left leftIndices, .arrayElem right rightIndices =>
      left == right && coreMemArrayIndicesMayOverlap leftIndices rightIndices
  | .arrayBitSel left leftIndices _, .arrayBitSel right rightIndices _ =>
      left == right && coreMemArrayIndicesMayOverlap leftIndices rightIndices
  | .arrayBitSel left _ _, .ident right | .arrayBitSel left _ _, .arrayElem right _
  | .arrayBitSel left _ _, .arrayPart right _ .. => left == right
  | .arrayBitSel left _ _, .bitSel right _ | .arrayBitSel left _ _, .partSel right _ _
  | .arrayBitSel left _ _, .aggregateMember right _ => left == right
  | .arrayElem left _, .ident right | .arrayElem left _, .bitSel right _
  | .arrayElem left _, .partSel right _ _
  | .arrayElem left _, .arrayBitSel right _ _
  | .arrayElem left _, .arrayPart right _ .. | .arrayElem left _, .aggregateMember right _ =>
      left == right
  | .arrayPart left _ .., .ident right | .arrayPart left _ .., .bitSel right _
  | .arrayPart left _ .., .partSel right _ _ | .arrayPart left _ .., .arrayElem right _
  | .arrayPart left _ .., .arrayBitSel right _ _
  | .arrayPart left _ .., .arrayPart right _ .. | .arrayPart left _ .., .aggregateMember right _ =>
      left == right
  | .aggregateMember left _, .ident right | .aggregateMember left _, .bitSel right _
  | .aggregateMember left _, .partSel right _ _ | .aggregateMember left _, .arrayElem right _
  | .aggregateMember left _, .arrayBitSel right _ _
  | .aggregateMember left _, .arrayPart right _ .. | .aggregateMember left _, .aggregateMember right _ =>
      left == right
  | .concat _, _ | _, .concat _ => false

def coreMemLhsMayOverlap (lhs rhs : PLhs) : Bool :=
  (coreMemLhsParts lhs).any fun left =>
    (coreMemLhsParts rhs).any (coreMemLhsMayOverlapAtom left)

def coreMemEventSources : List PProcess → List String
  | [] => []
  | .alwaysFF clock _ :: rest => clock :: coreMemEventSources rest
  | .alwaysFFNegedge clock _ :: rest => clock :: coreMemEventSources rest
  | .alwaysPlain clock _ :: rest => clock :: coreMemEventSources rest
  | .alwaysFFR clock reset _ _ :: rest =>
      clock :: reset :: coreMemEventSources rest
  | .alwaysEvent events _ :: rest =>
      events.map (·.signal) ++ coreMemEventSources rest
  | _ :: rest => coreMemEventSources rest

def coreMemWritesNameTwice (name : String) (writes : List String) : Bool :=
  (writes.filter (· == name)).length > 1

def coreMemSourceWrittenTwiceInBody (name : String) : List PProcess → Bool
  | [] => false
  | p :: rest =>
      coreMemWritesNameTwice name (coreMemProcWrites p) ||
        coreMemSourceWrittenTwiceInBody name rest

def coreMemSourceHasBlockingWrite (name : String) : List PProcess → Bool
  | [] => false
  | p :: rest =>
      (coreMemProcBlockingWrites p).contains name ||
        coreMemSourceHasBlockingWrite name rest

def coreMemFirstRepeatedEventSource : List String → List PProcess → Option String
  | [], _ => none
  | source :: rest, processes =>
      if coreMemSourceWrittenTwiceInBody source processes then some source
      else coreMemFirstRepeatedEventSource rest processes

def coreMemEventSourceMultiWriteViol (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  let processes := d.processes ++ generated
  match coreMemFirstRepeatedEventSource (coreMemEventSources processes) processes with
  | none => none
  | some source =>
      if coreMemSourceHasBlockingWrite source processes then
        some ("Event:multiple-write",
          s!"4.3/10.4.1: blocking event source '{source}' is written more than once in one process activation; intermediate update events are not modeled")
      else
        some ("Event:multiple-write",
          s!"4.6: NBA event source '{source}' is written more than once in one process activation; intermediate update events are not modeled")

/-! Canonical E uses one explicit settled start state for every fixture: all
declaration initializers and input values are installed, then continuous
assignments settle, before the first cycle.  IEEE 1800-2023 §9.2.2.2 runs an
`always_comb` once at time zero, and §9.6 runs runtime `initial` processes; if
either (or an `always_latch`) drives an edge source, that time-zero event is
outside this start-state discipline.  Refuse the syntactic shape until the
scheduler models the time-zero activation exactly. -/

def coreMemTimeZeroProcWrites : PProcess → List String
  | .alwaysComb body | .alwaysLatch body | .initial body => coreMemStmtWrites body
  | _ => []

def coreMemTimeZeroSourceWrites : PProcess → List String
  | .assign target _ => [target]
  | .assignL (.ident target) _ => [target]
  | p => coreMemTimeZeroProcWrites p

/-! A child input port connected directly to a top-level input is an alias,
not an independent time-zero driver.  Hierarchy elaboration represents the
§23.3.3 connection as a source-shaped continuous assignment, so the generic
time-zero guard must recognize this parser-native boundary.  A connection
from an internal signal remains a driver and is still checked. -/
def coreMemPortAliasAtTimeZero (d : PDesign) : PProcess → Bool
  | .assign target (.ident source) =>
      target.toList.contains '.' && coreMemInputPortB d source
  | .assignL (.ident target) (.ident source) =>
      target.toList.contains '.' && coreMemInputPortB d source
  | _ => false

def coreMemTimeZeroSourceWritesFor (d : PDesign) (p : PProcess) : List String :=
  if coreMemPortAliasAtTimeZero d p then [] else coreMemTimeZeroSourceWrites p

/-- Whether the process list contains any syntactic time-zero driver.  This
short-circuit keeps the event-source admission guard structural for edge-only
 designs, whose edge bodies are not time-zero activations. -/
def coreMemHasTimeZeroWriter : List PProcess → Bool
  | [] => false
  | .assign _ _ :: _ | .assignL _ _ :: _
  | .alwaysComb _ :: _ | .alwaysLatch _ :: _ | .initial _ :: _ => true
  | _ :: rest => coreMemHasTimeZeroWriter rest

def coreMemSourceWrittenAtTimeZero (name : String) : List PProcess → Bool
  | [] => false
  | p :: rest =>
      (coreMemTimeZeroSourceWrites p).contains name ||
        coreMemSourceWrittenAtTimeZero name rest

def coreMemSourceWrittenAtTimeZeroFor (d : PDesign) (name : String) : List PProcess → Bool
  | [] => false
  | p :: rest =>
      (coreMemTimeZeroSourceWritesFor d p).contains name ||
        coreMemSourceWrittenAtTimeZeroFor d name rest

def coreMemFirstTimeZeroEventSource (sources : List String) (processes : List PProcess) :
    Option String :=
  match sources with
  | [] => none
  | source :: rest =>
      if coreMemSourceWrittenAtTimeZero source processes then some source
      else coreMemFirstTimeZeroEventSource rest processes

def coreMemFirstTimeZeroEventSourceFor (d : PDesign) (sources : List String)
    (processes : List PProcess) : Option String :=
  match sources with
  | [] => none
  | source :: rest =>
      if coreMemSourceWrittenAtTimeZeroFor d source processes then some source
      else coreMemFirstTimeZeroEventSourceFor d rest processes

def coreMemTimeZeroEventSourceViol (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  let processes := d.processes ++ generated
  if !coreMemHasTimeZeroWriter processes then none else
  match coreMemFirstRepeatedEventSource (coreMemEventSources processes) processes with
  | some source =>
      if coreMemSourceWrittenAtTimeZeroFor d source processes then
        some ("Event:time-zero",
          s!"4.7/9.4.2: event source '{source}' is driven by an initial/always_comb/always_latch or continuous-assign activation at time zero; canonical E refuses the unresolved scheduling race")
      else none
  | none =>
      match coreMemFirstTimeZeroEventSourceFor d (coreMemEventSources processes) processes with
      | none => none
      | some source =>
          some ("Event:time-zero",
            s!"4.7/9.4.2: event source '{source}' is driven by an initial/always_comb/always_latch or continuous-assign activation at time zero; canonical E refuses the unresolved scheduling race")

/-! An input edge can coincide with the mandatory time-zero `always_comb`
activation even when the design itself does not drive the edge source.  The
environment supplies the first input row, so the source-shaped design cannot
establish which active-region activation happens first (§§4.7 and 9.2.2.2.2).
Refuse the mixed shape until the row interface carries an explicit time-zero
ordering witness. -/
def coreMemInputEdgeWithCombTimeZeroViol (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  let processes := d.processes ++ generated
  if coreMemHasTimeZeroWriter processes then
    match (coreMemEventSources processes).find? (coreMemInputPortB d) with
    | some source =>
        if processes.any (fun p => match p with | .alwaysComb _ => true | _ => false) then
          some ("Event:time-zero",
            s!"4.7/9.2.2.2.2: input edge '{source}' can race the mandatory always_comb time-zero activation; canonical E refuses the unresolved startup ordering")
        else none
    | none => none
  else none

def coreMemClockResetViol (_d : PDesign) (_generated : List PProcess) :
    Option (String × String) :=
  -- Canonical E now iterates NBA-caused clock/reset events in the same slot
  -- (§§4.4, 4.5); the ordinary run2 loader keeps its separate discipline guard.
  none

/-! Module-level metadata that is already represented by retained source nodes.
An empty input-only task has no runtime effect, and the two x/z markers carry
the literal as a source `PExpr.lit`; admitting these markers therefore does not
invent a process or a value.  An undriven four-state wire is admitted only
from the structured Slang metadata: IEEE 1800-2023 §6.6 gives every bit its z
startup value, while the absence of driver records means no resolution rule is
being inferred.  Other net shapes remain loud. -/

def coreMemAllowedOther (entry : String × String) : Bool :=
  entry.1 == "SubroutineSymbol:empty-task" ||
    entry.1 == "IntegerLiteral:unsized-xz-parametric" ||
    entry.1 == "ConversionExpression:xz-literal-parametric"

def coreMemNetMetadataAllowed (md : PNetMetadata) : Bool :=
  md.netKind == "Wire" && md.isNet && md.fourState && !md.signed &&
    md.driverReason == some "no driver: the net reads z" && md.driverRecords.isEmpty && md.width > 0

def coreMemDriverIntervalValid (width : Nat) (r : PNetDriver) : Bool :=
  let lo := r.bounds.1
  let hi := r.bounds.2
  0 ≤ lo && lo ≤ hi && hi < Int.ofNat width

def coreMemDriverIntervalsOverlap (a b : PNetDriver) : Bool :=
  a.bounds.1 ≤ b.bounds.2 && b.bounds.1 ≤ a.bounds.2

def coreMemDriverIntervalsDisjoint : List PNetDriver → Bool
  | [] => true
  | r :: rest =>
      rest.all (fun s => !coreMemDriverIntervalsOverlap r s) &&
        coreMemDriverIntervalsDisjoint rest

def coreMemDriverIntervalsCover (width : Nat) (records : List PNetDriver) : Bool :=
  (List.range width).all (fun bit =>
    let b := Int.ofNat bit
    records.any (fun r => r.bounds.1 ≤ b && b ≤ r.bounds.2))

def coreMemNetDriverProcessPresent (md : PNetMetadata) (processes : List PProcess) : Bool :=
  processes.any (fun p => match p with
    | .assign target _ => target == md.name
    | .assignL target _ => coreMemLhsRoot target == md.name
    | _ => false)

def coreMemContinuousDriverRecord (md : PNetMetadata) (r : PNetDriver) : Bool :=
  r.bounds == (0, Int.ofNat md.width - 1) &&
    r.ownerKind == "ContinuousAssignSymbol" && r.generated && r.source == md.name

def coreMemInstanceDriverRecord (md : PNetMetadata) (r : PNetDriver) : Bool :=
  coreMemDriverIntervalValid md.width r &&
    r.ownerKind == "InstanceSymbol" && r.ownerName != "" && r.source != ""

def coreMemNetDriverAllowed (md : PNetMetadata) (generated : List PProcess) : Bool :=
  !md.driverRecords.isEmpty && md.width > 0 &&
    coreMemNetDriverProcessPresent md generated &&
    ((md.driverRecords.all (coreMemContinuousDriverRecord md)) ||
      (md.driverRecords.all (coreMemInstanceDriverRecord md) &&
        coreMemDriverIntervalsDisjoint md.driverRecords &&
        coreMemDriverIntervalsCover md.width md.driverRecords))

def coreMemResolvedNetNames (d : PDesign) (generated : List PProcess) : List String :=
  d.netMetadata.filterMap fun md =>
    if md.driverRecords.length > 1 &&
        md.driverRecords.all (coreMemContinuousDriverRecord md) &&
        coreMemNetDriverAllowed md generated then some md.name else none

def coreMemNetAllowed (d : PDesign) (generated : List PProcess) (kind name : String) : Bool :=
  d.others.any (fun entry => entry.1 == kind && entry.2 == name) &&
    d.netMetadata.any (fun md => md.name == name &&
      (coreMemNetMetadataAllowed md || coreMemNetDriverAllowed md generated ||
       (d.primitives.any (fun p => p.target.name == name))))

/-! A generated net marker lives in `GenItem`, rather than `PDesign.others`.
The parser-native metadata is retained on the design above, and the marker is
admitted only when that metadata proves either an undriven four-state net or a
single generated continuous driver.  The latter check is against the fully
expanded source-shaped process list, so a marker cannot silently erase a net
whose driver was not retained.  IEEE 1800-2023 §§6.6 and 27.4. -/
def coreMemGeneratedNetAllowed (d : PDesign) (generated : List PProcess)
    (kind name : String) : Bool :=
  (kind == "NetSymbol:net-z" || kind == "PortSymbol:net-z") &&
    d.netMetadata.any (fun md => md.name == name &&
      (coreMemNetMetadataAllowed md || coreMemNetDriverAllowed md generated))

def coreMemDropGeneratedNetMarkers (d : PDesign) (generated : List PProcess) : List PProcess :=
  generated.filter fun p =>
    match p with
    | .unsupported kind name => !coreMemGeneratedNetAllowed d generated kind name
    | _ => true

def coreMemMetadataIsOutput (d : PDesign) (name : String) : Bool :=
  d.others.any fun entry => entry.1 == "PortSymbol:net-z" && entry.2 == name

def coreMemFirstUnsupportedOther (d : PDesign) (generated : List PProcess) : List (String × String) → Option (String × String)
  | [] => none
  | entry :: rest =>
      if coreMemAllowedOther entry ||
          ((entry.1 == "NetSymbol:net-z" || entry.1 == "PortSymbol:net-z") &&
            coreMemNetAllowed d generated entry.1 entry.2) then
        coreMemFirstUnsupportedOther d generated rest
      else some entry

def coreMemNetDecls (d : PDesign) (generated : List PProcess) : List Decl :=
  d.netMetadata.filter (fun md => !md.generated) |>.filterMap fun md =>
    if coreMemNetMetadataAllowed md || coreMemNetDriverAllowed md generated ||
        d.primitives.any (fun p => p.target.name == md.name) then
      let dc : Decl := { name := md.name, width := md.width, isOutput := coreMemMetadataIsOutput d md.name, isNet := true, init := some (LVec.replicate md.width .lz) }
      some dc
    else none

def coreMemMetadataType (md : PNetMetadata) : PType :=
  if md.width == 1 then .packed [] (some 1)
  else .packed [⟨.int (Int.ofNat md.width - 1), .int 0⟩] (some md.width)

def coreMemMetadataDecl (md : PNetMetadata) : PDecl :=
  { name := md.name, type := coreMemMetadataType md, isSigned := md.signed,
    twoState := !md.fourState, isNet := md.isNet }

def coreMemMetadataDecls : List PNetMetadata → List PDecl
  | [] => []
  | md :: rest => coreMemMetadataDecl md :: coreMemMetadataDecls rest

/-! ## Source-shaped generate expansion

Generate elaboration selects and repeats the parser's process nodes; it does
not lower their bodies into `Process2` or expand memory declarations into
cells. A concrete genvar is retained as an integer expression in the copied
source node, so the canonical executor still sees the original `PProcess` /
`PStmt` shape and the native `MemState` route.
-/

/-! The lexical constants active while walking one generate instance.  Genvars
and generate-local parameters are kept separately so a genvar has the
shadowing priority required by IEEE 1800 section 27.4. -/
structure CoreMemScope where
  genvars : List (String × Int) := []
  /-- Generate-block labels paired with the active instance index. -/
  genLabels : List (String × Int) := []
  /-- Names declared directly by the active generate body.  References to
  module-level signals keep their module scope, while these names receive
  the active generate-instance prefix. -/
  generatedDecls : List String := []
  /-- Unpacked declarations in the active conditional-generate branch. Slang
  retains their hierarchical declaration name while references in the branch
  retain the source leaf name. -/
  memoryAliases : List (String × String) := []
  localParams : List (String × Int) := []
  /-- Non-INT generate-local constants retain their declared width and
  signedness while their lexical scope is substituted. -/
  localNParams : List (String × (Int × Nat × Bool)) := []
deriving Repr, Inhabited

/-- Replace the template iteration index in a generated declaration name with
the active instance's index. Slang's symbolic envelope names declarations
from the first elaborated generate entry, such as `g[0].t`. During source-
shaped expansion IEEE 1800-2023 §§27.4-27.6 require each active instance to
own its lexical name, so the canonical memory route substitutes the active
genvar in the structured name before uniqueness and process checks. -/
def coreMemSubstName (scope : CoreMemScope) (name : String) : String :=
  scope.genvars.foldl (fun acc (g, v) =>
    acc.replace ("[$genvar:" ++ g ++ "]") ("[" ++ toString v ++ "]")) name

@[simp] theorem coreMemSubstName_empty (name : String) :
    coreMemSubstName ({ } : CoreMemScope) name = name := by
  rfl

def coreMemLeafName (name : String) : String :=
  (name.splitOn ".").getLastD name

/- Resolve the source leaf used by a process body to the declaration copied for
   the active generate instance.  Slang retains `mem_q` in the process AST even
   when the declaration is named `g_bank[$genvar:l].mem_q`.  The direct body
   declarations are prepended while descending, so `find?` follows the lexical
   shadowing order of nested generate scopes. -/
def coreMemGeneratedSourceName (scope : CoreMemScope) (name : String) : String :=
  (scope.generatedDecls.find? (fun candidate => coreMemLeafName candidate == name)).getD name

def coreMemGeneratedName (scope : CoreMemScope) (name : String) : String :=
  let sourceName := coreMemGeneratedSourceName scope name
  let name := coreMemSubstName scope sourceName
  match scope.genLabels with
  | [] => name
  | labels =>
      if !scope.generatedDecls.contains sourceName then name
      else if labels.any (fun (g, _) => sourceName.startsWith (g ++ "[")) then
        labels.foldl (fun acc (g, v) =>
          acc.replace (g ++ "[0]") (g ++ "[" ++ toString v ++ "]")) name
      else labels.reverse.foldl
        (fun acc (g, v) => g ++ "[" ++ toString v ++ "]." ++ acc) name

def coreMemScopedName (scope : CoreMemScope) (name : String) : String :=
  coreMemGeneratedName scope name

@[simp] theorem coreMemScopedName_empty (name : String) :
    coreMemScopedName ({ } : CoreMemScope) name = name := by
  rfl

def coreMemMemoryAliases : List PDecl → List (String × String)
  | [] => []
  | d :: rest =>
      let tail := coreMemMemoryAliases rest
      if d.unpackedDims.isEmpty then tail
      else (coreMemLeafName d.name, d.name) :: tail

def coreMemBranchDecls : List GenItem → List PDecl
  | [] => []
  | .decl d :: rest => d :: coreMemBranchDecls rest
  | _ :: rest => coreMemBranchDecls rest

def coreMemMemoryName (scope : CoreMemScope) (name : String) : String :=
  (scope.memoryAliases.lookup name).getD name

def coreMemDirectGeneratedDeclNames : List GenItem → List String
  | [] => []
  | .decl d :: rest => d.name :: coreMemDirectGeneratedDeclNames rest
  | _ :: rest => coreMemDirectGeneratedDeclNames rest

def coreMemScopeEnv (env : IEnv) (scope : CoreMemScope) : IEnv :=
  let env' := scope.localParams.reverse.foldl
    (fun e (n, v) => e.bindVal n v) env
  let env' := scope.localNParams.reverse.foldl
    (fun e (n, (v, w, s)) => e.bindNVal n v w s) env'
  let env' := scope.genvars.reverse.foldl (fun e (n, v) => e.bindVal n v) env'
  -- Record how many leading bindings belong to generate scopes, so that a
  -- module function called here is evaluated in the module scope
  -- (`IEnv.declEnv`, IEEE 1800-2023 §13.4.3).
  { env' with scopedVals := env.scopedVals + scope.localParams.length + scope.genvars.length,
              scopedNVals := env.scopedNVals + scope.localNParams.length }

/-! Evaluate a generate-local parameter in the active lexical scope.  The
canonical memory executor carries integer constants across generated
source-shaped nodes and preserves the declared width and signedness of a
non-INT constant. IEEE 1800-2023 §§6.20.2 and 27.4. -/
def coreMemBindLocalParam (env : IEnv) (scope : CoreMemScope) (p : PLocalParam) :
    Res CoreMemScope :=
  match bindLocalC (coreMemScopeEnv env scope) p with
  | .error e => .unsupported
      s!"GenerateDecl:LocalParam: generate-local parameter '{p.name}': {e}"
  | .ok env' =>
      match env'.intVal? p.name with
      | some v => .ok { scope with localParams := (p.name, v) :: scope.localParams }
      | none =>
          match env'.nvals.lookup p.name with
          | some (v, w, s) =>
              .ok { scope with localNParams := (p.name, (v, w, s)) :: scope.localNParams }
          | none => .unsupported
              s!"GenerateDecl:LocalParam: generate-local parameter '{p.name}': non-INT type is outside the canonical E scope"

def coreMemSubstExpr (scope : CoreMemScope) : PExpr → PExpr
  | .genvarRef n =>
      match scope.genvars.lookup n with
      | some v => .int v
      | none => .genvarRef n
  | .paramRef n none =>
      match scope.localParams.lookup n with
      | some v => .int v
      | none =>
          match scope.localNParams.lookup n with
          | some (v, w, s) =>
              if s then .signedResize w (.lit (.ofInt w v))
              else .lit (.ofInt w v)
          | none => .paramRef n none
  | .ident n =>
      match scope.localParams.lookup n with
      | some v => .int v
      | none =>
          match scope.localNParams.lookup n with
          | some (v, w, s) =>
              if s then .signedResize w (.lit (.ofInt w v))
              else .lit (.ofInt w v)
          | none =>
              match scope.genLabels with
              | [] => .ident n
              | _ => .ident (coreMemGeneratedName scope n)
  | .unsupported k t =>
      if k == "Syntax:Identifier:unresolved" then
        match scope.localParams.lookup t with
        | some v => .int v
        | none =>
            match scope.localNParams.lookup t with
            | some (v, w, s) =>
                if s then .signedResize w (.lit (.ofInt w v))
                else .lit (.ofInt w v)
            | none => .unsupported k t
      else .unsupported k t
  | .unary op a => .unary op (coreMemSubstExpr scope a)
  | .binary op a b => .binary op (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
  | .ternary c a b => .ternary (coreMemSubstExpr scope c) (coreMemSubstExpr scope a)
      (coreMemSubstExpr scope b)
  | .concat xs => .concat (xs.map (coreMemSubstExpr scope))
  | .resize w a => .resize w (coreMemSubstExpr scope a)
  | .signedResize w a => .signedResize w (coreMemSubstExpr scope a)
  | .squash2 w a => .squash2 w (coreMemSubstExpr scope a)
  | .sysCall fn a => .sysCall fn (coreMemSubstExpr scope a)
  | .bitSel a b => .bitSel (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
  | .partSel a b c => .partSel (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
      (coreMemSubstExpr scope c)
  | .repl a b => .repl (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
  | .reduce op a => .reduce op (coreMemSubstExpr scope a)
  | .cast s a => .cast s (coreMemSubstExpr scope a)
  | .arrayElem n xs => match scope.genLabels with
      | [] => .arrayElem (coreMemMemoryName scope n) (xs.map (coreMemSubstExpr scope))
      | _ => .arrayElem (coreMemGeneratedName scope (coreMemMemoryName scope n)) (xs.map (coreMemSubstExpr scope))
  | .arrayPart n xs mode a b => match scope.genLabels with
      | [] => .arrayPart (coreMemMemoryName scope n) (xs.map (coreMemSubstExpr scope)) mode
          (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
      | _ => .arrayPart (coreMemGeneratedName scope (coreMemMemoryName scope n)) (xs.map (coreMemSubstExpr scope)) mode
          (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
  | .functionCall n xs => .functionCall n (xs.map (coreMemSubstExpr scope))
  | e => e
termination_by e => sizeOf e

def coreMemSubstLhs (scope : CoreMemScope) : PLhs → PLhs
  | .ident n => match scope.genLabels with
      | [] => .ident n
      | _ => .ident (coreMemGeneratedName scope n)
  | .bitSel n i => match scope.genLabels with
      | [] => .bitSel n (coreMemSubstExpr scope i)
      | _ => .bitSel (coreMemGeneratedName scope n) (coreMemSubstExpr scope i)
  | .partSel n a b => match scope.genLabels with
      | [] => .partSel n (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
      | _ => .partSel (coreMemGeneratedName scope n) (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
  | .concat xs => .concat (xs.map (coreMemSubstLhs scope))
  | .arrayElem n xs => match scope.genLabels with
      | [] => .arrayElem (coreMemMemoryName scope n) (xs.map (coreMemSubstExpr scope))
      | _ => .arrayElem (coreMemGeneratedName scope (coreMemMemoryName scope n)) (xs.map (coreMemSubstExpr scope))
  | .arrayBitSel n xs bit => match scope.genLabels with
      | [] => .arrayBitSel (coreMemMemoryName scope n) (xs.map (coreMemSubstExpr scope)) (coreMemSubstExpr scope bit)
      | _ => .arrayBitSel (coreMemGeneratedName scope (coreMemMemoryName scope n)) (xs.map (coreMemSubstExpr scope)) (coreMemSubstExpr scope bit)
  | .arrayPart n xs mode a b => match scope.genLabels with
      | [] => .arrayPart (coreMemMemoryName scope n) (xs.map (coreMemSubstExpr scope)) mode
          (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
      | _ => .arrayPart (coreMemGeneratedName scope (coreMemMemoryName scope n)) (xs.map (coreMemSubstExpr scope)) mode
          (coreMemSubstExpr scope a) (coreMemSubstExpr scope b)
  | .aggregateMember n path => match scope.genLabels with
      | [] => .aggregateMember n (path.map fun (field, ix) => (field, ix.map (coreMemSubstExpr scope)))
      | _ => .aggregateMember (coreMemGeneratedName scope n)
          (path.map fun (field, ix) => (field, ix.map (coreMemSubstExpr scope)))
termination_by e => sizeOf e

def coreMemSubstDim (scope : CoreMemScope) (d : PDim) : PDim :=
  { msb := coreMemSubstExpr scope d.msb, lsb := coreMemSubstExpr scope d.lsb }

def coreMemSubstType (scope : CoreMemScope) : PType → PType
  | .packed dims resolved => .packed (dims.map (coreMemSubstDim scope)) resolved
  | .typeRef n pkg resolved => .typeRef n pkg resolved
  | .unrecoverable resolved => .unrecoverable resolved

def coreMemSubstDecl (scope : CoreMemScope) (d : PDecl) : PDecl :=
  let name := match scope.genLabels with
    | [] => d.name
    | _ => coreMemGeneratedName { scope with generatedDecls := d.name :: scope.generatedDecls } d.name
  { name := name, type := coreMemSubstType scope d.type,
    unpackedDims := d.unpackedDims.map (coreMemSubstDim scope),
    isSigned := d.isSigned, twoState := d.twoState, isInput := d.isInput,
    isOutput := d.isOutput, isNet := d.isNet,
    init := d.init.map (coreMemSubstExpr scope), flatBase := d.flatBase,
    flatIndex := d.flatIndex }

mutual
def coreMemSubstStmt (scope : CoreMemScope) : PStmt → PStmt
  | .blockingAssign n e => match scope.genLabels with
      | [] => .blockingAssign n (coreMemSubstExpr scope e)
      | _ => .blockingAssign (coreMemGeneratedName scope n) (coreMemSubstExpr scope e)
  | .nbaAssign n e => match scope.genLabels with
      | [] => .nbaAssign n (coreMemSubstExpr scope e)
      | _ => .nbaAssign (coreMemGeneratedName scope n) (coreMemSubstExpr scope e)
  | .ifStmt c t e => .ifStmt (coreMemSubstExpr scope c) (coreMemSubstStmt scope t)
      (coreMemSubstStmtOpt scope e)
  | .block xs => .block (coreMemSubstStmtList scope xs)
  | .forLoop n i c s b => .forLoop n (coreMemSubstExpr scope i)
      (coreMemSubstExpr scope c) (coreMemSubstExpr scope s) (coreMemSubstStmt scope b)
  | .blockingAssignL l e => .blockingAssignL (coreMemSubstLhs scope l)
      (coreMemSubstExpr scope e)
  | .nbaAssignL l e => .nbaAssignL (coreMemSubstLhs scope l)
      (coreMemSubstExpr scope e)
  | .caseStmt s items d mode check =>
      .caseStmt (coreMemSubstExpr scope s)
        (coreMemSubstCaseItems scope items) (coreMemSubstStmtOpt scope d) mode check
  | s => s
termination_by structural s => s

def coreMemSubstStmtOpt (scope : CoreMemScope) : Option PStmt → Option PStmt
  | none => none
  | some s => some (coreMemSubstStmt scope s)
termination_by structural o => o

def coreMemSubstStmtList (scope : CoreMemScope) : List PStmt → List PStmt
  | [] => []
  | s :: ss => coreMemSubstStmt scope s :: coreMemSubstStmtList scope ss
termination_by structural xs => xs

def coreMemSubstCaseItems (scope : CoreMemScope) :
    List (List PExpr × PStmt) → List (List PExpr × PStmt)
  | [] => []
  | (ps, b) :: rest =>
      (ps.map (coreMemSubstExpr scope), coreMemSubstStmt scope b) ::
        coreMemSubstCaseItems scope rest
termination_by structural xs => xs

def coreMemSubstProcess (scope : CoreMemScope) : PProcess → PProcess
  | .alwaysFF c b => .alwaysFF (coreMemScopedName scope c) (coreMemSubstStmt scope b)
  | .alwaysFFNegedge c b => .alwaysFFNegedge (coreMemScopedName scope c) (coreMemSubstStmt scope b)
  | .alwaysPlain c b => .alwaysPlain (coreMemScopedName scope c) (coreMemSubstStmt scope b)
  | .alwaysComb b => .alwaysComb (coreMemSubstStmt scope b)
  | .alwaysLatch b => .alwaysLatch (coreMemSubstStmt scope b)
  | .alwaysImplicit b => .alwaysImplicit (coreMemSubstStmt scope b)
  | .alwaysEvent events b => .alwaysEvent (events.map fun e => { e with signal := coreMemScopedName scope e.signal }) (coreMemSubstStmt scope b)
  | .assign n e => .assign (coreMemScopedName scope n) (coreMemSubstExpr scope e)
  | .assignL l e => .assignL (coreMemSubstLhs scope l) (coreMemSubstExpr scope e)
  | .alwaysFFR c r b h => .alwaysFFR (coreMemScopedName scope c) (coreMemScopedName scope r) (coreMemSubstStmt scope b) h
  | .initial b => .initial (coreMemSubstStmt scope b)
  | p => p
end

def coreMemBindVals (env : IEnv) (scope : CoreMemScope) : IEnv :=
  let env := scope.localParams.reverse.foldl
    (fun e (n, v) => e.bindVal n v) env
  let env := scope.localNParams.reverse.foldl
    (fun e (n, (v, w, s)) => e.bindNVal n v w s) env
  scope.genvars.reverse.foldl (fun e (n, v) => e.bindVal n v) env

/-! Active generated declarations are collected from the same source-shaped
walk as generated processes.  A declaration is copied once for each active
generate instance, with genvar references substituted in its dimensions;
inactive branches are never visited.  This is the declaration half of IEEE
1800-2023 §§27.4/27.5 and deliberately does not lower a declaration to cells.
-/

mutual
def coreMemGeneratedDeclsItem (env : IEnv) (iterFuel : Nat)
    (scope : CoreMemScope) : GenItem → Res (List PDecl)
  | .process _ | .unsupported _ _ | .inst _ | .elabSystemTask .. => .ok []
  | .decl d => .ok [coreMemSubstDecl scope d]
  | .localParam _ => .ok []
  | .genIf cond thenB elseB =>
      match evalGenGuard (coreMemBindVals env scope) cond with
      | .error e => .unsupported s!"generate if: {e}"
      | .ok v =>
          if v != 0 then
            do
              let scope' := { scope with
                memoryAliases := coreMemMemoryAliases (coreMemBranchDecls thenB) ++ scope.memoryAliases }
              let (ds, _) ← coreMemGeneratedDeclsList env iterFuel scope' thenB
              pure ds
          else
            do
              let scope' := { scope with
                memoryAliases := coreMemMemoryAliases (coreMemBranchDecls elseB) ++ scope.memoryAliases }
              let (ds, _) ← coreMemGeneratedDeclsList env iterFuel scope' elseB
              pure ds
  | .genFor label g initE bound step _rc body =>
      let env' := coreMemBindVals env scope
      match evalConstInt env' initE with
      | .ok i0 => do
          let vs ← coreMemGenvarSeq env' g bound step iterFuel i0
          vs.foldlM (init := []) fun acc v => do
            let labelName : String := label.getD ""
            let labels := (labelName, v) :: scope.genLabels
            let scope0 := { scope with genvars := (g, v) :: scope.genvars }
            let scope1 := { scope0 with genLabels := labels }
            let scope' := { scope1 with generatedDecls :=
              coreMemDirectGeneratedDeclNames body ++ scope.generatedDecls }
            let (ds, _) ← coreMemGeneratedDeclsList env iterFuel scope' body
            .ok (acc ++ ds)
      | .error e => .unsupported s!"generate for: {e}"

def coreMemGeneratedDeclsList (env : IEnv) (iterFuel : Nat)
    (scope : CoreMemScope) : List GenItem → Res (List PDecl × CoreMemScope)
  | [] => .ok ([], scope)
  | .localParam p :: rest => do
      let scope' ← coreMemBindLocalParam env scope p
      coreMemGeneratedDeclsList env iterFuel scope' rest
  | it :: rest => do
      let ds ← coreMemGeneratedDeclsItem env iterFuel scope it
      let (tail, scope') ← coreMemGeneratedDeclsList env iterFuel scope rest
      .ok (ds ++ tail, scope')
end

def coreMemDeclNamesUnique (decls : List PDecl) : Bool :=
  let names := decls.map (fun d => d.name)
  names.eraseDups.length == names.length

mutual
def coreMemExpandItem (env : IEnv) (iterFuel : Nat) (scope : CoreMemScope) :
    GenItem → Res (List PProcess)
  | .process p => .ok [coreMemSubstProcess scope p]
  | .elabSystemTask n path => do
      elabSystemTask (coreMemBindVals env scope) n path
      .ok []
  | .decl _ => .ok []
  | .localParam _ => .ok []
  | .unsupported k t => .ok [.unsupported k t]
  | .inst i => .ok [.unsupported "Instance"
      s!"module instance '{i.name}' of '{i.module}' outside the canonical E memory route"]
  | .genIf cond thenB elseB =>
      match evalGenGuard (coreMemBindVals env scope) cond with
      | .error e => .unsupported s!"generate if: {e}"
      | .ok v =>
          if v != 0 then
            do
              let scope' := { scope with
                memoryAliases := coreMemMemoryAliases (coreMemBranchDecls thenB) ++ scope.memoryAliases }
              let (ps, _) ← coreMemExpandList env iterFuel scope' thenB
              pure ps
          else
            do
              let scope' := { scope with
                memoryAliases := coreMemMemoryAliases (coreMemBranchDecls elseB) ++ scope.memoryAliases }
              let (ps, _) ← coreMemExpandList env iterFuel scope' elseB
              pure ps
  | .genFor label g initE bound step _rc body =>
      let env' := coreMemBindVals env scope
      match evalConstInt env' initE with
      | .ok i0 => do
          let vs ← coreMemGenvarSeq env' g bound step iterFuel i0
          vs.foldlM (init := []) fun acc v => do
            let labelName : String := label.getD ""
            let labels := (labelName, v) :: scope.genLabels
            let scope0 := { scope with genvars := (g, v) :: scope.genvars }
            let scope1 := { scope0 with genLabels := labels }
            let scope' := { scope1 with generatedDecls :=
              coreMemDirectGeneratedDeclNames body ++ scope.generatedDecls }
            let (ps, _) ← coreMemExpandList env iterFuel scope' body
            .ok (acc ++ ps)
      | .error e => .unsupported s!"generate for: {e}"

def coreMemExpandList (env : IEnv) (iterFuel : Nat) (scope : CoreMemScope) :
    List GenItem → Res (List PProcess × CoreMemScope)
  | [] => .ok ([], scope)
  | .localParam p :: rest => do
      let scope' ← coreMemBindLocalParam env scope p
      coreMemExpandList env iterFuel scope' rest
  | it :: rest => do
      let ps ← coreMemExpandItem env iterFuel scope it
      let (qs, scope') ← coreMemExpandList env iterFuel scope rest
      .ok (ps ++ qs, scope')

def coreMemExpandIters (env : IEnv) (iterFuel : Nat) (scope : CoreMemScope)
    (g : String) : List Int → List GenItem → Res (List PProcess)
  | [], _ => .ok []
  | v :: vs, body => do
      let scope' := { scope with genvars := (g, v) :: scope.genvars }
      let (ps, _) ← coreMemExpandList env iterFuel scope' body
      let qs ← coreMemExpandIters env iterFuel scope g vs body
      .ok (ps ++ qs)
  termination_by structural vs => vs
end

/-! A continuous-assignment pass is source ordered.  IEEE 1800-2023
§4.5/§10.3 requires the slot to remain active until every driver is current;
the present E route uses one pass, so it admits only the sufficient
topological-source-order shape.  Keep this check on the retained `PExpr` /
`PLhs` nodes: it is an admission guard, not a lowering of the source. -/
mutual
def coreMemSignalNames : PExpr → List String
  | .ident n => [n]
  | .arrayElem n is => n :: coreMemSignalNamesList is
  | .arrayPart n is _ a b => n :: (coreMemSignalNamesList is ++ coreMemSignalNames a ++ coreMemSignalNames b)
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => coreMemSignalNames a
  | .binary _ a b | .bitSel a b | .repl a b => coreMemSignalNames a ++ coreMemSignalNames b
  | .ternary c a b | .partSel c a b =>
      coreMemSignalNames c ++ coreMemSignalNames a ++ coreMemSignalNames b
  | .concat xs | .functionCall _ xs => coreMemSignalNamesList xs
  | .aggregateMember n _ => [n]
  | .packageAggElem pkg n index => (pkg ++ "::" ++ n) :: coreMemSignalNames index
  | .lit _ | .paramRef _ _ | .genvarRef _ | .enumRef _ _ _ | .int _ | .fill _
  | .typeBits ..
  | .unsupported _ _ => []

def coreMemSignalNamesList : List PExpr → List String
  | [] => []
  | x :: xs => coreMemSignalNames x ++ coreMemSignalNamesList xs
end

def coreMemLhsTargets : PLhs → List String
  | .ident n | .bitSel n _ | .partSel n _ _ | .arrayElem n _ | .arrayBitSel n _ _ | .arrayPart n .. => [n]
  | .aggregateMember n _ => [n]
  | .concat xs => xs.flatMap coreMemLhsTargets

def coreMemAssignTargets : List CoreMemProc → List String
  | [] => []
  | .assign target _ :: rest => coreMemLhsTargets target ++ coreMemAssignTargets rest
  | _ :: rest => coreMemAssignTargets rest

def coreMemAssignTopoB : List CoreMemProc → Bool
  | [] => true
  | p :: rest =>
      (match p with
       | .assign _ value =>
           (coreMemSignalNames value).all fun name =>
             !(coreMemAssignTargets (p :: rest)).contains name
       | _ => true) && coreMemAssignTopoB rest

def CoreMemDesign.assignTopoB (E : CoreMemDesign) : Bool :=
  coreMemAssignTopoB E.processes.toList

mutual
def coreMemPExprHasMemory : PExpr → Bool
  | .arrayElem .. | .arrayPart .. => true
  | .aggregateMember .. | .packageAggElem .. => true
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => coreMemPExprHasMemory a
  | .binary _ a b => coreMemPExprHasMemory a || coreMemPExprHasMemory b
  | .ternary c a b => coreMemPExprHasMemory c || coreMemPExprHasMemory a || coreMemPExprHasMemory b
  | .concat xs | .functionCall _ xs => coreMemPExprHasMemoryList xs
  | .bitSel a b | .repl a b => coreMemPExprHasMemory a || coreMemPExprHasMemory b
  | .partSel a b c => coreMemPExprHasMemory a || coreMemPExprHasMemory b || coreMemPExprHasMemory c
  | .lit _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .fill _ | .unsupported .. => false

def coreMemPExprHasMemoryList : List PExpr → Bool
  | [] => false
  | x :: xs => coreMemPExprHasMemory x || coreMemPExprHasMemoryList xs

end

mutual
def coreMemPLhsHasMemory : PLhs → Bool
  | .arrayElem .. | .arrayBitSel .. | .arrayPart .. => true
  | .aggregateMember .. => true
  | .bitSel _ i => coreMemPExprHasMemory i
  | .partSel _ msb lsb => coreMemPExprHasMemory msb || coreMemPExprHasMemory lsb
  | .concat xs => coreMemPLhsHasMemoryList xs
  | .ident _ => false

def coreMemPLhsHasMemoryList : List PLhs → Bool
  | [] => false
  | x :: xs => coreMemPLhsHasMemory x || coreMemPLhsHasMemoryList xs

end

def coreMemPAssignTarget : PProcess → Option String
  | .assign target _ => some target
  | .assignL target _ => some target.name
  | _ => none

def coreMemPAssignValue : PProcess → Option PExpr
  | .assign _ value | .assignL _ value => some value
  | _ => none

def coreMemPAssignUsesMemory : PProcess → Bool
  | .assignL target value => coreMemPLhsHasMemory target || coreMemPExprHasMemory value
  | .assign _ value => coreMemPExprHasMemory value
  | _ => false

def coreMemPAssignLhsKeys : PLhs → List (String × List PExpr)
  | .ident name | .bitSel name _ | .partSel name _ _ => [(name, [])]
  | .arrayElem name indices | .arrayPart name indices .. => [(name, indices)]
  | .arrayBitSel name indices bit => [(name, indices ++ [bit])]
  | .aggregateMember name _ => [(name, [])]
  | .concat parts => parts.flatMap coreMemPAssignLhsKeys
termination_by e => sizeOf e

mutual
def coreMemPExprMemoryKeys : PExpr → List (String × List PExpr)
  | .arrayElem name indices | .arrayPart name indices .. => [(name, indices)]
  | .bitSel base _ | .partSel base _ _ => coreMemPExprMemoryKeys base
  | .unary _ arg | .resize _ arg | .signedResize _ arg | .squash2 _ arg
  | .sysCall _ arg | .reduce _ arg | .cast _ arg => coreMemPExprMemoryKeys arg
  | .binary _ left right => coreMemPExprMemoryKeys left ++ coreMemPExprMemoryKeys right
  | .ternary cond thenE elseE =>
      coreMemPExprMemoryKeys cond ++ coreMemPExprMemoryKeys thenE ++ coreMemPExprMemoryKeys elseE
  | .concat parts => parts.flatMap coreMemPExprMemoryKeys
  | .repl count arg => coreMemPExprMemoryKeys count ++ coreMemPExprMemoryKeys arg
  | .aggregateMember name _ => [(name, [])]
  | _ => []
termination_by e => sizeOf e

def coreMemPExprMemoryKeysList : List PExpr → List (String × List PExpr)
  | [] => []
  | expr :: rest => coreMemPExprMemoryKeys expr ++ coreMemPExprMemoryKeysList rest
end

def coreMemMemoryKeyConcrete (key : String × List PExpr) : Bool :=
  key.2.all (fun index => match index with | .int _ => true | _ => false)

def coreMemPAssignMemoryKeysConcrete (p : PProcess) : Bool :=
  match p with
  | .assign _ _ => true
  | _ =>
      let targets := match p with
        | .assignL target _ => coreMemPAssignLhsKeys target
        | _ => []
      let values := match coreMemPAssignValue p with
        | some value => coreMemPExprMemoryKeys value
        | none => []
      (targets ++ values).all coreMemMemoryKeyConcrete

def coreMemPAssignTargets : List PProcess → List (String × List PExpr)
  | [] => []
  | .assign target _ :: rest => (target, []) :: coreMemPAssignTargets rest
  | .assignL target _ :: rest => coreMemPAssignLhsKeys target ++ coreMemPAssignTargets rest
  | _ :: rest => coreMemPAssignTargets rest

def coreMemPAssignMemoryTopoB : List PProcess → Bool
  | [] => true
  | p :: rest =>
      match coreMemPAssignTarget p, coreMemPAssignValue p with
      | some _, some value =>
          let laterTargets := coreMemPAssignTargets (p :: rest)
          let backward := (coreMemPExprMemoryKeys value).any (fun key => laterTargets.contains key)
          (!coreMemPAssignUsesMemory p || coreMemPAssignMemoryKeysConcrete p || !backward) &&
            coreMemPAssignMemoryTopoB rest
      | _, _ => coreMemPAssignMemoryTopoB rest

def coreMemHasEdgeProc : List PProcess → Bool
  | [] => false
  | p :: rest =>
      (match p with
       | .alwaysFF .. | .alwaysFFNegedge .. | .alwaysPlain .. | .alwaysFFR .. => true
       | _ => false) || coreMemHasEdgeProc rest

/-! Comb/latch/implicit bodies are activated after the edge pass, but this
executor does not yet run a dependency scheduler to a fixed point.  Therefore
admit only a source-order topological fragment: a reactive process may not
read a signal written by itself or by a later reactive process.  A later
writer is the syntactic witness of a backward dependency (and a mutual pair
is a cycle).  Continuous assignments are excluded from this guard because
`settleCanonical` evaluates their scalar layer before reactive bodies; the
memory-assignment boundary is handled separately. -/

mutual

def coreMemStmtReadNames : PStmt → List String
  | .localDecl _ _ init => init.toList.flatMap coreMemSignalNames
  | .automaticDecl _ _ init => init.toList.flatMap coreMemSignalNames
  | .blockingAssign _ value | .nbaAssign _ value => coreMemSignalNames value
  | .blockingAssignL target value | .nbaAssignL target value =>
      coreMemLhsReadNames target ++ coreMemSignalNames value
  | .ifStmt cond yes none => coreMemSignalNames cond ++ coreMemStmtReadNames yes
  | .ifStmt cond yes (some no) =>
      coreMemSignalNames cond ++ coreMemStmtReadNames yes ++ coreMemStmtReadNames no
  | .block body => coreMemStmtReadNamesList body
  | .forLoop _ initE condition step body =>
      coreMemSignalNames initE ++ coreMemSignalNames condition ++
        coreMemSignalNames step ++ coreMemStmtReadNames body
  | .caseStmt subject items none _ _ =>
      coreMemSignalNames subject ++ coreMemCaseReadNames items
  | .caseStmt subject items (some defaultBody) _ _ =>
      coreMemSignalNames subject ++ coreMemCaseReadNames items ++
        coreMemStmtReadNames defaultBody
  | .unsupported _ _ => []

def coreMemStmtReadNamesList : List PStmt → List String
  | [] => []
  | stmt :: rest => coreMemStmtReadNames stmt ++ coreMemStmtReadNamesList rest

def coreMemCaseReadNames : List (List PExpr × PStmt) → List String
  | [] => []
  | item :: rest =>
      coreMemSignalNamesList item.1 ++ coreMemStmtReadNames item.2 ++
        coreMemCaseReadNames rest

def coreMemLhsReadNames : PLhs → List String
  | .ident _ => []
  | .bitSel _ index => coreMemSignalNames index
  | .partSel _ msb lsb => coreMemSignalNames msb ++ coreMemSignalNames lsb
  | .concat parts => coreMemLhsReadNamesList parts
  | .arrayElem _ indices | .arrayPart _ indices .. => coreMemSignalNamesList indices
  | .arrayBitSel _ indices bit => coreMemSignalNamesList indices ++ coreMemSignalNames bit
  | .aggregateMember _ path =>
      (path.filterMap (fun step => step.2)).flatMap coreMemSignalNames

def coreMemLhsReadNamesList : List PLhs → List String
  | [] => []
  | lhs :: rest => coreMemLhsReadNames lhs ++ coreMemLhsReadNamesList rest

end

def coreMemPProcessEdgeSources : PProcess → List String
  | .alwaysFF clock _ | .alwaysFFNegedge clock _ | .alwaysPlain clock _ => [clock]
  | .alwaysFFR clock reset _ _ => [clock, reset]
  | .alwaysEvent events _ => events.map (·.signal)
  | _ => []

def coreMemPProcessEdgeEvents : PProcess → List (String × PEventEdge)
  | .alwaysFF clock _ | .alwaysPlain clock _ => [(clock, .posedge)]
  | .alwaysFFNegedge clock _ => [(clock, .negedge)]
  | .alwaysFFR clock reset _ resetHigh =>
      [(clock, .posedge), (reset, if resetHigh then .posedge else .negedge)]
  | .alwaysEvent events _ => events.map fun event => (event.signal, event.edge)
  | _ => []

def coreMemEventEdgesOverlap : PEventEdge → PEventEdge → Bool
  | .any, _ | _, .any => true
  | .both, _ | _, .both => true
  | .posedge, .posedge | .negedge, .negedge => true
  | .posedge, .negedge | .negedge, .posedge => false

def coreMemPProcessReadNames : PProcess → List String
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysFFR _ _ body _ | .alwaysEvent _ body => coreMemStmtReadNames body
  | _ => []

/-! A continuous assignment is a source-shaped reader edge.  When an edge
process reads its target, the values that can reach that target are also part
of the edge reader's visibility.  Close this relation transitively with a
finite kernel reduction so assignment chains and hierarchy-flattened port
aliases are covered without introducing a fixed-point scheduler. -/
def coreMemAssignSources (processes : List PProcess) (target : String) : List String :=
  processes.flatMap fun p =>
    match p with
    | .assign name value => if name == target then coreMemSignalNames value else []
    | .assignL lhs value =>
        if coreMemLhsRoot lhs == target then coreMemSignalNames value else []
    | _ => []

def coreMemReadNamesThroughAssign (processes : List PProcess) : Nat → List String → List String
  | 0, names => names
  | fuel + 1, names =>
      let expanded := (names ++ names.flatMap (coreMemAssignSources processes)).eraseDups
      if expanded == names then names else coreMemReadNamesThroughAssign processes fuel expanded

def coreMemEventSourcesThroughAssign (processes : List PProcess) :
    Nat → List (String × PEventEdge) → List (String × PEventEdge)
  | 0, events => events
  | fuel + 1, events =>
      let expanded :=
        (events ++ events.flatMap fun event =>
          (coreMemAssignSources processes event.1).map fun source => (source, event.2)).eraseDups
      if expanded == events then events
      else coreMemEventSourcesThroughAssign processes fuel expanded

def coreMemPProcessAllReadNames : PProcess → List String
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body
  | .alwaysFFR _ _ body _ | .alwaysEvent _ body | .initial body =>
      coreMemStmtReadNames body
  | .assign _ value => coreMemSignalNames value
  | .assignL target value => coreMemLhsReadNames target ++ coreMemSignalNames value
  | _ => []

/-! A same-region event-source race requires an implicit combinational writer
whose own sensitivity reads the edge source it writes. Continuous assignments,
primitive outputs, and child-port propagation are separate propagation
boundaries and do not satisfy this condition. -/
def coreMemEventSourceSameRegionWriterProcess : PProcess → Bool
  | .alwaysImplicit _ => true
  | _ => false

def coreMemEventSourceSameRegionWriter
    (processes : List PProcess) (edge : PProcess) : Bool :=
  let edgeSources := coreMemPProcessEdgeSources edge
  processes.any (fun p =>
    coreMemEventSourceSameRegionWriterProcess p &&
      (coreMemPProcessAllReadNames p).any edgeSources.contains &&
      (coreMemProcWrites p).any edgeSources.contains)

def coreMemReactiveDriverSources (processes : List PProcess) (target : String) : List String :=
  processes.flatMap fun p =>
    match p with
    | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body =>
        if (coreMemProcWriteLhss p).any (fun lhs => coreMemLhsRoot lhs == target) then
          coreMemPProcessAllReadNames p
        else []
    | _ => []

def coreMemDriverSources (processes : List PProcess) (target : String) : List String :=
  (coreMemAssignSources processes target ++ coreMemReactiveDriverSources processes target).eraseDups

def coreMemReadNamesThroughDrivers (processes : List PProcess) : Nat → List String → List String
  | 0, names => names
  | fuel + 1, names =>
      let expanded := (names ++ names.flatMap (coreMemDriverSources processes)).eraseDups
      if expanded == names then names else coreMemReadNamesThroughDrivers processes fuel expanded

def coreMemPProcessReactive : PProcess → Bool
  | .alwaysComb _ | .alwaysLatch _ | .alwaysImplicit _ => true
  | .alwaysEvent events _ => events.any (fun e => e.edge == .any)
  | _ => false

def coreMemPreemptiveBlockingPair (p q : PProcess) : Bool :=
  let pWrites := coreMemProcBlockingWrites p
  let qWrites := coreMemProcBlockingWrites q
  let pExposes := coreMemPProcessReactive p && pWrites.length > 1
  let qExposes := coreMemPProcessReactive q && qWrites.length > 1
  (pExposes && pWrites.any (fun name => (coreMemPProcessAllReadNames q).contains name)) ||
    (qExposes && qWrites.any (fun name => (coreMemPProcessAllReadNames p).contains name))

def coreMemPreemptiveBlockingViolAt (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest =>
      coreMemPreemptiveBlockingPair p q || coreMemPreemptiveBlockingViolAt p rest

def coreMemPreemptiveBlockingViol : List PProcess → Bool
  | [] | [_] => false
  | p :: rest =>
      coreMemPreemptiveBlockingViolAt p rest || coreMemPreemptiveBlockingViol rest

def coreMemPreemptiveBlockingViolReport (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  if coreMemPreemptiveBlockingViol (d.processes ++ generated) then
    some ("Schedule:preemptive",
      "IEEE 1800-2023 §4.7 permits suspension between blocking writes; canonical E refuses a multi-write reactive process whose intermediate value another process can read")
  else none

def coreMemHasCommonEventSource (p q : PProcess) : Bool :=
  (coreMemPProcessEdgeEvents p).any (fun source =>
    (coreMemPProcessEdgeEvents q).any (fun other =>
      source.1 == other.1 && coreMemEventEdgesOverlap source.2 other.2))

def coreMemHasCommonEventSourceThroughAssign
    (processes : List PProcess) (p q : PProcess) : Bool :=
  (coreMemEventSourcesThroughAssign processes 32 (coreMemPProcessEdgeEvents p)).any
    (fun source =>
      (coreMemEventSourcesThroughAssign processes 32 (coreMemPProcessEdgeEvents q)).any
        (fun other => source.1 == other.1 && coreMemEventEdgesOverlap source.2 other.2))

def coreMemEdgeBlockingReadRacePair (p q : PProcess) : Bool :=
  coreMemHasCommonEventSource p q &&
    ((coreMemProcBlockingWrites p).any (fun name =>
      (coreMemPProcessReadNames q).contains name) ||
     (coreMemProcBlockingWrites q).any (fun name =>
      (coreMemPProcessReadNames p).contains name))

def coreMemEdgeMultipleWritePair (p q : PProcess) : Bool :=
  coreMemHasCommonEventSource p q &&
    (coreMemProcWriteLhss p).any (fun lhs =>
      (coreMemProcWriteLhss q).any (coreMemLhsMayOverlap lhs))

def coreMemEdgeMultipleWriteAt (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest =>
      coreMemEdgeMultipleWritePair p q || coreMemEdgeMultipleWriteAt p rest

def coreMemEdgeMultipleWrite : List PProcess → Bool
  | [] | [_] => false
  | p :: rest =>
      coreMemEdgeMultipleWriteAt p rest || coreMemEdgeMultipleWrite rest

def coreMemEdgeMultipleWritePairThroughAssign
    (processes : List PProcess) (p q : PProcess) : Bool :=
  coreMemHasCommonEventSourceThroughAssign processes p q &&
    (coreMemProcWriteLhss p).any (fun lhs =>
      (coreMemProcWriteLhss q).any (coreMemLhsMayOverlap lhs))

def coreMemEdgeMultipleWriteAtThroughAssign
    (processes : List PProcess) (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest =>
      coreMemEdgeMultipleWritePairThroughAssign processes p q ||
        coreMemEdgeMultipleWriteAtThroughAssign processes p rest

def coreMemEdgeMultipleWriteThroughAssignFrom
    (allProcesses : List PProcess) : List PProcess → Bool
  | [] | [_] => false
  | p :: rest =>
      coreMemEdgeMultipleWriteAtThroughAssign allProcesses p rest ||
        coreMemEdgeMultipleWriteThroughAssignFrom allProcesses rest

def coreMemEdgeMultipleWriteThroughAssign (processes : List PProcess) : Bool :=
  coreMemEdgeMultipleWriteThroughAssignFrom processes processes

def coreMemEdgeMultipleWriteViol (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  let processes := d.processes ++ generated
  if coreMemEdgeMultipleWriteThroughAssign processes then
    some ("Event:multiple-write",
      "4.7/10.4.1: same-event processes write the same variable; the standard leaves the update order open and canonical E refuses the race")
  else none

def coreMemEdgeBlockingReadRacePairThroughAssign
    (processes : List PProcess) (p q : PProcess) : Bool :=
  coreMemHasCommonEventSourceThroughAssign processes p q &&
    ((coreMemProcBlockingWrites p).any (fun name =>
      (coreMemReadNamesThroughDrivers processes 32 (coreMemPProcessReadNames q)).contains name) ||
     (coreMemProcBlockingWrites q).any (fun name =>
       (coreMemReadNamesThroughDrivers processes 32 (coreMemPProcessReadNames p)).contains name))

def coreMemEdgeBlockingReadRaceAt (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest =>
      coreMemEdgeBlockingReadRacePair p q || coreMemEdgeBlockingReadRaceAt p rest

def coreMemEdgeBlockingReadRace : List PProcess → Bool
  | [] | [_] => false
  | p :: rest => coreMemEdgeBlockingReadRaceAt p rest || coreMemEdgeBlockingReadRace rest

def coreMemEdgeBlockingReadRaceAtThroughAssign
    (processes : List PProcess) (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest =>
      coreMemEdgeBlockingReadRacePairThroughAssign processes p q ||
        coreMemEdgeBlockingReadRaceAtThroughAssign processes p rest

def coreMemEdgeBlockingReadRaceThroughAssignFrom
    (allProcesses : List PProcess) : List PProcess → Bool
  | [] | [_] => false
  | p :: rest =>
      coreMemEdgeBlockingReadRaceAtThroughAssign allProcesses p rest ||
        coreMemEdgeBlockingReadRaceThroughAssignFrom allProcesses rest

def coreMemEdgeBlockingReadRaceThroughAssign
    (processes : List PProcess) : Bool :=
  match processes with
  | [] | [_] => false
  | _ => coreMemEdgeBlockingReadRaceThroughAssignFrom processes processes

/-! A blocking write can create the event that wakes a second edge process in
the same time slot. That process runs in the Active region while a sibling
edge process on the original source may still have its nonblocking update in
the NBA region. If the derived-clock process reads that sibling's value, the
visibility depends on the legal Active-region order. -/
def coreMemDerivedClockBlockingRaceAt
    (allProcesses : List PProcess) (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest =>
      let sharedSource := coreMemHasCommonEventSource p q
      let dataWrites := coreMemProcWrites q
      let derived := allProcesses.any fun r =>
        (coreMemEventSourcesThroughAssign allProcesses 32
          (coreMemPProcessEdgeEvents r)).any fun event =>
            (coreMemProcBlockingWrites p).contains event.1 &&
            !(coreMemPProcessEdgeSources q).contains event.1 &&
            dataWrites.any fun name => (coreMemPProcessReadNames r).contains name
      (sharedSource && derived) || coreMemDerivedClockBlockingRaceAt allProcesses p rest

def coreMemDerivedClockBlockingRaceFrom
    (allProcesses : List PProcess) : List PProcess → Bool
  | [] | [_] => false
  | p :: rest =>
      coreMemDerivedClockBlockingRaceAt allProcesses p rest ||
        coreMemDerivedClockBlockingRaceFrom allProcesses rest

def coreMemDerivedClockBlockingRace (allProcesses : List PProcess) : Bool :=
  coreMemDerivedClockBlockingRaceFrom allProcesses allProcesses

/-! A clock derived from a blocking write is an event-queue boundary, even
when the derived value is carried through a continuous assignment, a
combinational process, a primitive, or an elaborated child-port connection.
The one-slot executor cannot run the awakened process in the Active region
before the same step's NBA region.  Compute the parser-tree driver closure
from every blocking write and refuse every edge process whose clock lies in
that closure.  This is deliberately a structural sufficient condition. -/
def coreMemBlockingClockTargetsStep
    (processes : List PProcess) (primitives : List PPrimitive)
    (targets : List String) : List String :=
  let processTargets := processes.flatMap fun p =>
    match p with
    | .assign target value =>
        if (coreMemSignalNames value).any (targets.contains) then [target] else []
    | .assignL target value =>
        if (coreMemSignalNames value).any (targets.contains) then [coreMemLhsRoot target] else []
    | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body =>
        if (coreMemStmtReadNames body).any (targets.contains) then
          (coreMemStmtWrites body).eraseDups
        else []
    | _ => []
  let primitiveTargets := primitives.flatMap fun p =>
    if (p.inputs.flatMap coreMemSignalNames).any (targets.contains) then
      [coreMemLhsRoot p.target]
    else []
  (targets ++ processTargets ++ primitiveTargets).eraseDups

def coreMemBlockingClockTargets
    (processes : List PProcess) (primitives : List PPrimitive) :
    Nat → List String → List String
  | 0, targets => targets
  | fuel + 1, targets =>
      let expanded := coreMemBlockingClockTargetsStep processes primitives targets
      if expanded == targets then targets
      else coreMemBlockingClockTargets processes primitives fuel expanded

def coreMemBlockingDerivedClockViol
    (d : PDesign) (generated : List PProcess) : Bool :=
  let processes := d.processes ++ generated
  let blockingTargets := (processes.flatMap coreMemProcBlockingWrites).eraseDups
  let clockTargets := coreMemBlockingClockTargets processes d.primitives 32 blockingTargets
  processes.any fun p => (coreMemPProcessEdgeSources p).any (clockTargets.contains)

/-! A primitive output can establish a derived clock during the time-zero
    continuous-assignment region.  The current edge executor has no startup
    event queue, so it would miss the posedge produced while that output moves
    from x to a driven value.  Refuse this parser-shaped family until the
    startup Active-region transition is modelled. -/
def coreMemPrimitiveDerivedStartupViol
    (d : PDesign) (generated : List PProcess) : Bool :=
  let processes := d.processes ++ generated
  let startupTargets := (d.processes.flatMap fun p =>
    match p with
    | .initial _ => coreMemProcBlockingWrites p
    | _ => [])
  let clockTargets := coreMemBlockingClockTargets processes d.primitives 32 startupTargets
  d.primitives.any fun primitive =>
    let target := coreMemLhsRoot primitive.target
    clockTargets.contains target &&
      processes.any fun p => (coreMemPProcessEdgeSources p).contains target

/-! A primitive input written by a time-zero `initial` process is outside the
    current startup executor.  The primitive is evaluated before the initial
    process writes are replayed, so its output can remain `x` even though the
    IEEE 1800 Active-region update makes the input known (§§4.4-4.7, 28).
    Refuse this source-shaped family until the initial-to-primitive update is
    represented in the startup event queue. -/
def coreMemPrimitiveInitialInputViol
    (d : PDesign) (generated : List PProcess) : Bool :=
  let processes := d.processes ++ generated
  let initialWrites := processes.foldl (fun names p =>
    match p with
    | .initial body => (coreMemStmtBlockingWritesExecutable body) ++ names
    | _ => names) []
  d.primitives.any fun primitive =>
    (primitive.inputs.flatMap coreMemSignalNames).any (initialWrites.contains)

/-! The time-zero edge rule is stated in terms of the race, rather than the
    syntax of its writers.  At time zero an edge process P waits on a source
    changed by startup process A, reads a value v, and a distinct startup
    process C writes v.  IEEE 1800-2023 §§4.4–4.7 leave the order of those
    Active-region activations open, while §§9.2.2.2.2 and 9.2.2.3 make the
    `always_comb` and `always_latch` activations occur at time zero.  A and C
    may be `initial`, a continuous assignment, `always_comb`, `always_latch`,
    or `always @*`.  Follow both writers through the scalar combinational
    drivers.  A process that reads no such v, or one process that writes both
    values in fixed statement order, is not this race. -/
def coreMemStartupProcess : PProcess → Bool
  | .initial _ | .alwaysComb _ | .alwaysLatch _ | .alwaysImplicit _
  | .assign _ _ | .assignL _ _ => true
  | _ => false

def coreMemStartupWrites : PProcess → List String
  | .initial body | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body =>
      coreMemStmtBlockingWrites body
  | .assign target _ => [target]
  | .assignL target _ => [coreMemLhsRoot target]
  | _ => []

def coreMemStartupRaceValuePair
    (processes : List PProcess) (primitives : List PPrimitive)
    (readSources : List String) : List PProcess → Bool
  | [] => false
  | c :: rest =>
      let valueTargets := coreMemBlockingClockTargets processes primitives 32
        (coreMemStartupWrites c)
      (coreMemStartupProcess c && readSources.any (valueTargets.contains)) ||
        coreMemStartupRaceValuePair processes primitives readSources rest

def coreMemStartupRaceForEdgeFrom
    (processes : List PProcess) (primitives : List PPrimitive)
    (edgeSources readSources : List String) : List PProcess → List PProcess → Bool
  | _ , [] => false
  | before, a :: rest =>
      let sourceTargets := coreMemBlockingClockTargets processes primitives 32
        (coreMemStartupWrites a)
      let otherWriters := before ++ rest
      ((coreMemStartupProcess a && edgeSources.any (sourceTargets.contains)) &&
          coreMemStartupRaceValuePair processes primitives readSources otherWriters) ||
        coreMemStartupRaceForEdgeFrom processes primitives edgeSources readSources
          (before ++ [a]) rest

def coreMemStartupRaceForEdge
    (processes : List PProcess) (primitives : List PPrimitive)
    (edge : PProcess) : Bool :=
  coreMemStartupRaceForEdgeFrom processes primitives
    (coreMemPProcessEdgeSources edge)
    (coreMemReadNamesThroughDrivers processes 32 (coreMemPProcessReadNames edge))
    [] processes

/-- What a process other than an edge process can write, at time zero or in answer to a change. -/
def coreMemStartupOrReactiveWrites : PProcess → List String
  | .assign target _ => [target]
  | .assignL target _ => [coreMemLhsRoot target]
  | .initial body => coreMemStmtBlockingWrites body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body => coreMemStmtBlockingWrites body ++ coreMemStmtWrites body
  | _ => []

/-- Some process that is not an edge process, or a primitive, writes one of `sources`. -/
def coreMemReactivelyDriven (processes : List PProcess) (primitives : List PPrimitive) (sources : List String) : Bool :=
  processes.any (fun p => (coreMemStartupOrReactiveWrites p).any sources.contains) ||
    primitives.any fun p => sources.contains (coreMemLhsRoot p.target)

def coreMemStartupRaceForEdgeQuick (processes : List PProcess) (primitives : List PPrimitive) (edge : PProcess) : Bool :=
  coreMemReactivelyDriven processes primitives (coreMemPProcessEdgeSources edge) &&
    coreMemStartupRaceForEdge processes primitives edge

theorem coreMemStep_mem {ps : List PProcess} {prims : List PPrimitive} {ts : List String} {x : String}
    (h : x ∈ coreMemBlockingClockTargetsStep ps prims ts) :
    x ∈ ts ∨ (∃ p ∈ ps, x ∈ coreMemStartupOrReactiveWrites p) ∨ ∃ p ∈ prims, x = coreMemLhsRoot p.target := by
  simp only [coreMemBlockingClockTargetsStep, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at h
  rcases h with (h | ⟨p, hp, h⟩) | ⟨p, hp, h⟩
  · exact .inl h
  · refine .inr (.inl ⟨p, hp, ?_⟩)
    cases p <;> simp only [coreMemStartupOrReactiveWrites] at h ⊢ <;> (try split at h) <;> simp_all
  · refine .inr (.inr ⟨p, hp, ?_⟩)
    split at h <;> simp_all

theorem coreMemTargets_mem {ps : List PProcess} {prims : List PPrimitive} {x : String} : ∀ (fuel : Nat) (ts : List String),
    x ∈ coreMemBlockingClockTargets ps prims fuel ts →
    x ∈ ts ∨ (∃ p ∈ ps, x ∈ coreMemStartupOrReactiveWrites p) ∨ ∃ p ∈ prims, x = coreMemLhsRoot p.target
  | 0, _, h => .inl h
  | n + 1, ts, h => by
    simp only [coreMemBlockingClockTargets] at h
    split at h
    · exact .inl h
    · rcases coreMemTargets_mem n _ h with h | h
      · exact coreMemStep_mem h
      · exact .inr h

theorem coreMemStartupWrites_sub (p : PProcess) {x : String} (h : x ∈ coreMemStartupWrites p) : x ∈ coreMemStartupOrReactiveWrites p := by
  cases p <;> simp_all [coreMemStartupWrites, coreMemStartupOrReactiveWrites]

theorem coreMemStartupRaceFrom_false {ps : List PProcess} {prims : List PPrimitive} {src rd : List String}
    (h : coreMemReactivelyDriven ps prims src = false) : ∀ (rest before : List PProcess), (∀ p ∈ rest, p ∈ ps) →
    coreMemStartupRaceForEdgeFrom ps prims src rd before rest = false
  | [], _, _ => rfl
  | a :: rest, before, hs => by
    have hn : src.any (coreMemBlockingClockTargets ps prims 32 (coreMemStartupWrites a)).contains = false := by
      simp only [coreMemReactivelyDriven, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, List.contains_iff_mem, not_exists, not_and] at h
      simp only [List.any_eq_false, List.contains_iff_mem]
      intro x hx hc
      rcases coreMemTargets_mem 32 _ hc with hc | ⟨p, hp, hc⟩ | ⟨p, hp, rfl⟩
      · exact h.1 a (hs a List.mem_cons_self) x (coreMemStartupWrites_sub a hc) hx
      · exact h.1 p hp x hc hx
      · exact h.2 p hp hx
    simp only [coreMemStartupRaceForEdgeFrom, hn, Bool.and_false, Bool.false_and, Bool.false_or]
    exact coreMemStartupRaceFrom_false h rest _ fun p hp => hs p (List.mem_cons_of_mem _ hp)

/-- **The cheap test changes nothing.** -/
theorem coreMemStartupRaceForEdge_quick (ps : List PProcess) (prims : List PPrimitive) (edge : PProcess) :
    coreMemStartupRaceForEdgeQuick ps prims edge = coreMemStartupRaceForEdge ps prims edge := by
  unfold coreMemStartupRaceForEdgeQuick
  cases h : coreMemReactivelyDriven ps prims (coreMemPProcessEdgeSources edge) with
  | true => rfl
  | false => exact (coreMemStartupRaceFrom_false h ps [] fun _ h => h).symm

/-! A startup edge chain is another unresolved time-zero case.  A startup
    process changes the source of edge process P, P changes a second source,
    and edge process Q waits on that second source.  The Active/NBA boundary
    leaves whether Q sees the change in this slot open.  The test deliberately
    requires distinct edge processes and a startup-written first source, so a
    normal clocked derived edge remains in the region-order path. -/
def coreMemStartupEdgeChainRaceAt
    (processes : List PProcess) (primitives : List PPrimitive)
    (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest =>
      let startupWrites := processes.foldl (fun names process =>
        if coreMemStartupProcess process then
          coreMemStartupWrites process ++ names
        else names) []
      let startupTargets := coreMemBlockingClockTargets processes primitives 32 startupWrites
      let pSources := coreMemPProcessEdgeSources p
      let pWrites := coreMemProcWrites p
      (pSources.any (startupTargets.contains) &&
        pWrites.any (coreMemPProcessEdgeSources q).contains) ||
        coreMemStartupEdgeChainRaceAt processes primitives p rest

def coreMemStartupEdgeChainRaceFrom
    (processes : List PProcess) (primitives : List PPrimitive) : List PProcess → Bool
  | [] => false
  | p :: rest =>
      coreMemStartupEdgeChainRaceAt processes primitives p rest ||
        coreMemStartupEdgeChainRaceFrom processes primitives rest

def coreMemStartupEdgeChainRace
    (processes : List PProcess) (primitives : List PPrimitive) : Bool :=
  coreMemStartupEdgeChainRaceFrom processes primitives processes

def coreMemEdgeBlockingReadRaceViol (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  let allProcesses := d.processes ++ generated
  let hasRegionOrder := coreMemBlockingDerivedClockViol d generated
  let timeZeroRace :=
    allProcesses.any fun edge =>
      let edgeSources := coreMemPProcessEdgeSources edge
      let directAssignSource := allProcesses.any fun p =>
        match p with
        | .assign target _ => edgeSources.contains target
        | .assignL target _ => edgeSources.contains (coreMemLhsRoot target)
        | _ => false
      !(edgeSources.isEmpty) && !directAssignSource &&
        coreMemStartupRaceForEdgeQuick allProcesses d.primitives edge
  let startupEdgeChainRace :=
    coreMemStartupEdgeChainRace allProcesses d.primitives
  let eventSourceWriter :=
    allProcesses.any (coreMemEventSourceSameRegionWriter allProcesses)
  let topCombGlitch := generated.isEmpty &&
    d.processes.countP (fun p =>
      match p with
      | .alwaysComb _ => true
      | _ => false) ≥ 2 && d.processes.any (fun p =>
    match p with
    | .alwaysComb body =>
        let writes := coreMemStmtWrites body
        let reads := coreMemStmtReadNames body
        let eventWrite := writes.any (fun name =>
          d.processes.any (fun q =>
            (coreMemPProcessEdgeSources q).contains name))
        let upstreamComb := d.processes.countP (fun q =>
          match q with
          | .alwaysComb upstream =>
              (coreMemStmtWrites upstream).any (reads.contains)
          | _ => false) ≥ 2
        eventWrite && upstreamComb
    | _ => false)
  /- IEEE 1800-2023 §§4.4–4.7, 9.2.2.2.2 and 9.2.2.3 leave the relative
     activation of distinct startup writers open at time zero.  Refuse when
     one writer changes an edge source, the edge process reads a value reached
     by a second writer, and no fixed statement order can connect those writes. -/
  if eventSourceWriter || timeZeroRace || startupEdgeChainRace || topCombGlitch || (!hasRegionOrder &&
      (coreMemEdgeBlockingReadRaceThroughAssign allProcesses ||
        coreMemDerivedClockBlockingRace allProcesses)) then
    some ("Event:edge-blocking-race",
      "4.7/10.4.1: same-edge blocking read/write processes have schedule-dependent visibility; canonical E refuses the race")
  else none

def coreMemCommonWrites : List (List String) → List String
  | [] => []
  | writes :: rest => writes.filter fun name => rest.all (List.contains · name)

/-! A reactive body may read a signal that it assigned earlier in the same
process.  That sequential source order is defined by IEEE 1800-2023 §9.2.2.2
and does not create an inter-process scheduling cycle.  Keep only reads that
occur before the body's first write to the same name when checking the
cross-process dependency guard. -/

mutual
def coreMemStmtReadBeforeWritesFrom (written : List String) : PStmt → List String × List String
  | .localDecl name _ init =>
      ((init.toList.flatMap coreMemSignalNames).filter (fun n => !written.contains n), name :: written)
  | .automaticDecl _ _ init =>
      ((init.toList.flatMap coreMemSignalNames).filter (fun n => !written.contains n), written)
  | .blockingAssign name value | .nbaAssign name value =>
      ((coreMemSignalNames value).filter (fun n => !written.contains n), name :: written)
  | .blockingAssignL target value | .nbaAssignL target value =>
      let reads := coreMemLhsReadNames target ++ coreMemSignalNames value
      (reads.filter (fun n => !written.contains n), target.name :: written)
  | .ifStmt cond yes none =>
      let condReads := (coreMemSignalNames cond).filter (fun n => !written.contains n)
      let (yesReads, _) := coreMemStmtReadBeforeWritesFrom written yes
      (condReads ++ yesReads, written)
  | .ifStmt cond yes (some no) =>
      let condReads := (coreMemSignalNames cond).filter (fun n => !written.contains n)
      let (yesReads, yesWrites) := coreMemStmtReadBeforeWritesFrom written yes
      let (noReads, noWrites) := coreMemStmtReadBeforeWritesFrom written no
      (condReads ++ yesReads ++ noReads,
        coreMemCommonWrites [yesWrites, noWrites])
  | .block body => coreMemStmtReadBeforeWritesListFrom written body
  | .forLoop _ initE condition step body =>
      let initReads := (coreMemSignalNames initE).filter (fun n => !written.contains n)
      let condReads := (coreMemSignalNames condition).filter (fun n => !written.contains n)
      let stepReads := (coreMemSignalNames step).filter (fun n => !written.contains n)
      let (bodyReads, _) := coreMemStmtReadBeforeWritesFrom written body
      (initReads ++ condReads ++ stepReads ++ bodyReads, written)
  | .caseStmt subject items none _ _ =>
      let subjectReads := (coreMemSignalNames subject).filter (fun n => !written.contains n)
      let itemReads := coreMemCaseReadBeforeWritesFrom written items
      (subjectReads ++ itemReads.1, written)
  | .caseStmt subject items (some defaultBody) _ _ =>
      let subjectReads := (coreMemSignalNames subject).filter (fun n => !written.contains n)
      let itemReads := coreMemCaseReadBeforeWritesFrom written items
      let (defaultReads, _) := coreMemStmtReadBeforeWritesFrom written defaultBody
      let (_, defaultWrites) := coreMemStmtReadBeforeWritesFrom written defaultBody
      let commonWrites :=
        if items.isEmpty then defaultWrites
        else coreMemCommonWrites [defaultWrites, itemReads.2]
      (subjectReads ++ itemReads.1 ++ defaultReads,
        commonWrites)
  | .unsupported _ _ => ([], written)

def coreMemStmtReadBeforeWritesListFrom (written : List String) : List PStmt → List String × List String
  | [] => ([], written)
  | stmt :: rest =>
      let (reads, written') := coreMemStmtReadBeforeWritesFrom written stmt
      let (restReads, restWritten) := coreMemStmtReadBeforeWritesListFrom written' rest
      (reads ++ restReads, restWritten)

def coreMemCaseReadBeforeWritesFrom (written : List String) :
    List (List PExpr × PStmt) → List String × List String
  | [] => ([], [])
  | [item] =>
      let patternReads := (coreMemSignalNamesList item.1).filter (fun n => !written.contains n)
      let (bodyReads, bodyWrites) := coreMemStmtReadBeforeWritesFrom written item.2
      (patternReads ++ bodyReads, bodyWrites)
  | item :: rest =>
      let patternReads := (coreMemSignalNamesList item.1).filter (fun n => !written.contains n)
      let (bodyReads, bodyWrites) := coreMemStmtReadBeforeWritesFrom written item.2
      let (restReads, restWrites) := coreMemCaseReadBeforeWritesFrom written rest
      (patternReads ++ bodyReads ++ restReads,
        coreMemCommonWrites [bodyWrites, restWrites])

end

/-! Flow-sensitive self-read tracking keeps whole-signal writes distinct from
    indexed writes.  Selects use a private key containing the source-shaped
    expression, so a write to `t[0]` can discharge a later read of `t[0]` but
    cannot discharge `t[1]`.  A whole-signal write still discharges every
    select of that signal. -/
/-! Bit-level path walk for the source-shaped memory route.

The scalar `Process2` route uses `Stmt2.combViol`.  The memory route retains
`PStmt`, including procedural loops, so it performs the same walk here without
printing a select into a key.  Every read and write is a set of declared bits,
with runtime indices represented by the whole signal. -/

abbrev CoreMemBWin := CombGuard.BWin

private def coreMemBitWd (env : IEnv) : String → Option Nat :=
  fun n => env.widths.lookup n

private def coreMemBitWhole (env : IEnv) (n : String) : CoreMemBWin :=
  (n, 0, (coreMemBitWd env n).getD 0)

private def coreMemBitConst (env : IEnv) (e : PExpr) : Option Int :=
  match evalInt env e with
  | .ok v => some v
  | .error _ => none

private def coreMemBitRange (env : IEnv) (n : String) (msb lsb : PExpr) : CoreMemBWin :=
  match coreMemBitConst env msb, coreMemBitConst env lsb with
  | some m, some l =>
      if 0 ≤ l && l ≤ m then (n, l.toNat, (m - l).toNat + 1)
      else coreMemBitWhole env n
  | _, _ => coreMemBitWhole env n

private def coreMemBitRangeWrite (env : IEnv) (n : String) (msb lsb : PExpr) : CoreMemBWin :=
  match coreMemBitConst env msb, coreMemBitConst env lsb with
  | some m, some l =>
      if 0 ≤ l && l ≤ m then (n, l.toNat, (m - l).toNat + 1)
      else (n, 0, 0)
  | _, _ => (n, 0, 0)

private def coreMemBitIndex (env : IEnv) (n : String) (idx : PExpr) : CoreMemBWin :=
  match coreMemBitConst env idx with
  | some i => if 0 ≤ i then (n, i.toNat, 1) else (n, 0, 0)
  | none => coreMemBitWhole env n

/-! A runtime-indexed target has no definite write bit.  Reads use the
    conservative whole-signal window above, while writes use an empty window.
    This keeps the read and write sides of the rule distinct. -/
private def coreMemBitIndexWrite (env : IEnv) (n : String) (idx : PExpr) : CoreMemBWin :=
  match coreMemBitConst env idx with
  | some i =>
      match coreMemBitWd env n with
      | some width => if 0 ≤ i && i < (width : Int) then (n, i.toNat, 1) else (n, 0, 0)
      | none => (n, 0, 0)
  | none => (n, 0, 0)

private def coreMemBitIndexMayWrite (env : IEnv) (n : String) (idx : PExpr) : CoreMemBWin :=
  match coreMemBitConst env idx with
  | some i =>
      match coreMemBitWd env n with
      | some width => if 0 ≤ i && i < (width : Int) then (n, i.toNat, 1) else (n, 0, 0)
      | none => coreMemBitWhole env n
  | none => coreMemBitWhole env n

private def coreMemBitArrayElem (env : IEnv) (n : String) (indices : List PExpr) : CoreMemBWin :=
  match arrayElemWindow env n indices with
  | .ok (lo, width, true) =>
      if 0 ≤ lo then (n, lo.toNat, width) else coreMemBitWhole env n
  | .ok _ | .error _ => coreMemBitWhole env n

private def coreMemBitArrayElemWrite (env : IEnv) (n : String) (indices : List PExpr) : CoreMemBWin :=
  match arrayElemWindow env n indices with
  | .ok (lo, width, true) =>
      if 0 ≤ lo then (n, lo.toNat, width) else (n, 0, 0)
  | .ok _ | .error _ => (n, 0, 0)

private def coreMemBitArrayPart (env : IEnv) (n : String) (indices : List PExpr)
    (mode : PartMode) (a b : PExpr) : CoreMemBWin :=
  match arrayPartGeom env n indices mode a b with
  | .ok (base, true, stride, _, lo, hi) =>
      let offset := base + lo * (stride : Int)
      let width := ((hi - lo + 1) * (stride : Int)).toNat
      if 0 ≤ offset && 0 < width then (n, offset.toNat, width)
      else coreMemBitWhole env n
  | .ok _ | .error _ => coreMemBitWhole env n

private def coreMemBitArrayPartWrite (env : IEnv) (n : String) (indices : List PExpr)
    (mode : PartMode) (a b : PExpr) : CoreMemBWin :=
  match arrayPartGeom env n indices mode a b with
  | .ok (base, true, stride, _, lo, hi) =>
      let offset := base + lo * (stride : Int)
      let width := ((hi - lo + 1) * (stride : Int)).toNat
      if 0 ≤ offset && 0 < width then (n, offset.toNat, width)
      else (n, 0, 0)
  | .ok _ | .error _ => (n, 0, 0)

private def coreMemBitRoot : PExpr → Option String
  | .ident n => some n
  | .bitSel b _ | .partSel b _ _ => coreMemBitRoot b
  | .arrayElem n _ | .arrayPart n .. => some n
  | _ => none

/-! IEEE 1800-2023 §§7.2, 7.4 and 9.2.2.2.1. Use disjoint intervals
within one elaborated declaration for its fields and elements. These are
sets of bits for alias analysis only. The store remains source shaped. -/
private structure CoreMemBitEnv extends IEnv where
  aggregates : List CoreMemAggDecl

local instance : Coe CoreMemBitEnv IEnv := ⟨CoreMemBitEnv.toIEnv⟩

private def coreMemAggInterval (env : IEnv) : AggType →
    List (Option String × Option PExpr) → Option (Nat × Nat)
  | ty, [] => do return (0, ← ty.bitWidth?)
  | .struct fields, (some field, none) :: rest => do
      let (_, ty) ← fields.find? (fun p => p.1 == field)
      let prior ← AggType.bitWidthFields? (fields.takeWhile (fun p => p.1 != field))
      let (lo, width) ← coreMemAggInterval env ty rest
      return (prior + lo, width)
  | .array left right elem, (none, some index) :: rest => do
      let i ← coreMemBitConst env index
      guard (AggType.inRange left right i)
      let stride ← elem.bitWidth?
      let (lo, width) ← coreMemAggInterval env elem rest
      return ((left - i).natAbs * stride + lo, width)
  | _, _ => none
termination_by structural _ path => path

private def coreMemAggWindow (env : CoreMemBitEnv) (name : String)
    (path : List (Option String × Option PExpr)) (definite : Bool) : CoreMemBWin :=
  if env.aggregates.isEmpty then coreMemBitWhole env name else
  let interval := env.aggregates.find? (fun d => d.source.name == name) >>= fun d =>
    coreMemAggInterval env d.ty path
  match interval with
  | some (lo, width) => (name, lo, width)
  -- A runtime index may touch any cell and guarantees no particular cell.
  | none => if definite then (name, 0, 0) else coreMemBitWhole env name

mutual
private def coreMemBitPathReads (env : CoreMemBitEnv) :
    List (Option String × Option PExpr) → List CoreMemBWin
  | [] => []
  | (_, some index) :: rest => coreMemBitExprReads env index ++ coreMemBitPathReads env rest
  | (_, none) :: rest => coreMemBitPathReads env rest
termination_by structural path => path

private def coreMemBitExprReads (env : CoreMemBitEnv) : PExpr → List CoreMemBWin
  | .lit _ | .paramRef _ _ | .genvarRef _ | .enumRef _ _ _ | .int _ | .fill _
  | .typeBits .. | .unsupported _ _ => []
  | .ident n => [coreMemBitWhole env n]
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => coreMemBitExprReads env a
  | .binary _ l r => coreMemBitExprReads env l ++ coreMemBitExprReads env r
  | .ternary c t e => coreMemBitExprReads env c ++ coreMemBitExprReads env t ++ coreMemBitExprReads env e
  | .concat ps => coreMemBitExprReadsList env ps
  | .repl count a => coreMemBitExprReads env count ++ coreMemBitExprReads env a
  | .bitSel base idx =>
      let idxReads := coreMemBitExprReads env idx
      match coreMemBitRoot base with
      | some n => [coreMemBitIndex env n idx] ++ idxReads
      | none => coreMemBitExprReads env base ++ idxReads
  | .partSel base msb lsb =>
      let boundReads := coreMemBitExprReads env msb ++ coreMemBitExprReads env lsb
      match coreMemBitRoot base with
      | some n => [coreMemBitRange env n msb lsb] ++ boundReads
      | none => coreMemBitExprReads env base ++ boundReads
  | .arrayElem n indices =>
      coreMemBitArrayElem env n indices :: coreMemBitExprReadsList env indices
  | .arrayPart n indices mode a b =>
      coreMemBitArrayPart env n indices mode a b :: (coreMemBitExprReadsList env indices ++
        coreMemBitExprReads env a ++ coreMemBitExprReads env b)
  | .aggregateMember n path =>
      if env.aggregates.isEmpty then [coreMemBitWhole env n]
      else coreMemAggWindow env n path false :: coreMemBitPathReads env path
  | .packageAggElem _ _ idx => coreMemBitExprReads env idx
  | .functionCall _ args => coreMemBitExprReadsList env args
termination_by structural e => e

private def coreMemBitExprReadsList (env : CoreMemBitEnv) : List PExpr → List CoreMemBWin
  | [] => []
  | e :: es => coreMemBitExprReads env e ++ coreMemBitExprReadsList env es
termination_by structural es => es
end

mutual
private def coreMemBitLhsReads (env : CoreMemBitEnv) : PLhs → List CoreMemBWin
  | .ident _ => []
  | .bitSel _ idx => coreMemBitExprReads env idx
  | .partSel _ msb lsb => coreMemBitExprReads env msb ++ coreMemBitExprReads env lsb
  | .concat ps => coreMemBitLhsReadsList env ps
  | .arrayElem _ indices => coreMemBitExprReadsList env indices
  | .arrayBitSel _ indices bit => coreMemBitExprReadsList env indices ++ coreMemBitExprReads env bit
  | .arrayPart _ indices _ a b => coreMemBitExprReadsList env indices ++
      coreMemBitExprReads env a ++ coreMemBitExprReads env b
  | .aggregateMember n path =>
      -- Without elaborated aggregate geometry retain the existing whole-root
      -- read barrier. With it, only the selectors read on the LHS.
      if env.aggregates.isEmpty then [coreMemBitWhole env n]
      else coreMemBitPathReads env path

private def coreMemBitLhsReadsList (env : CoreMemBitEnv) : List PLhs → List CoreMemBWin
  | [] => []
  | t :: ts => coreMemBitLhsReads env t ++ coreMemBitLhsReadsList env ts

private def coreMemBitLhsWrites (env : CoreMemBitEnv) : PLhs → List CoreMemBWin
  | .ident n => [coreMemBitWhole env n]
  | .bitSel n idx => [coreMemBitIndexWrite env n idx]
  | .partSel n msb lsb => [coreMemBitRangeWrite env n msb lsb]
  | .concat ps => coreMemBitLhsWritesList env ps
  | .arrayElem n indices => [coreMemBitArrayElemWrite env n indices]
  | .arrayBitSel n indices bit =>
      match coreMemBitArrayElemWrite env n indices with
      | (root, lo, width) =>
          match coreMemBitConst env bit with
          | some i => if 0 ≤ i && i < width then [(root, lo + i.toNat, 1)]
                      else [(root, 0, 0)]
          | none => [(root, 0, 0)]
  | .arrayPart n indices mode a b => [coreMemBitArrayPartWrite env n indices mode a b]
  | .aggregateMember n path => [coreMemAggWindow env n path true]

private def coreMemBitLhsWritesList (env : CoreMemBitEnv) : List PLhs → List CoreMemBWin
  | [] => []
  | t :: ts => coreMemBitLhsWrites env t ++ coreMemBitLhsWritesList env ts
termination_by structural t => t
end

private def coreMemBitLhsMayWrites (env : CoreMemBitEnv) : PLhs → List CoreMemBWin
  | .ident n => [coreMemBitWhole env n]
  | .bitSel n idx => [coreMemBitIndexMayWrite env n idx]
  | .partSel n msb lsb =>
      match coreMemBitConst env msb, coreMemBitConst env lsb with
      | some m, some l =>
          if 0 ≤ l && l ≤ m then [coreMemBitRangeWrite env n msb lsb] else [(n, 0, 0)]
      | _, _ => [(n, 0, 0)]
  | .concat ps => ps.flatMap (coreMemBitLhsMayWrites env)
  | .arrayElem n indices =>
      match arrayElemWindow env n indices with
      | .ok (lo, width, true) =>
          if 0 ≤ lo then [(n, lo.toNat, width)] else [(n, 0, 0)]
      | .ok _ | .error _ => [(n, 0, 0)]
  | .arrayBitSel n indices bit =>
      match coreMemBitArrayElem env n indices with
      | (root, lo, width) =>
          match coreMemBitConst env bit with
          | some i => if 0 ≤ i && i < width then [(root, lo + i.toNat, 1)] else [(root, 0, 0)]
          | none => [(n, 0, 0)]
  | .arrayPart n indices mode a b =>
      match coreMemBitArrayPartWrite env n indices mode a b with
      | (root, lo, width) => if width = 0 then [(n, 0, 0)] else [(root, lo, width)]
  | .aggregateMember n path => [coreMemAggWindow env n path false]

private def coreMemBitLhsMayWritesList (env : CoreMemBitEnv) : List PLhs → List CoreMemBWin
  | [] => []
  | t :: ts => coreMemBitLhsMayWrites env t ++ coreMemBitLhsMayWritesList env ts

private def coreMemBitUnread (written reads : List CoreMemBWin) : List CoreMemBWin :=
  reads.flatMap (fun r => CombGuard.BWin.subAll r written)

structure CoreMemBitPath where
  pending : List CoreMemBWin
  /-- Bits definitely written earlier on this path. -/
  written : List CoreMemBWin
  /-- Bits potentially written anywhere on this path.  An unknown index has
      no definite bits, but it still writes the root signal for sensitivity. -/
  mayWritten : List CoreMemBWin
  /-- Choices made for stable control expressions on this path.  A repeated
  `if (c)` must use the same choice while `c` has not been written. -/
  conditions : List (PExpr × List CoreMemBWin × Bool)
  /-- Definitely assigned dynamic members and their selector dependencies. -/
  selections : List (PExpr × List String) := []

private def coreMemBitWindowsOverlap (left right : CoreMemBWin) : Bool :=
  (left.inter right).2.2 != 0

private def coreMemBitConditionOverwritten
    (writes : List CoreMemBWin) (condition : PExpr × List CoreMemBWin × Bool) : Bool :=
  condition.2.1.any (fun read => writes.any (coreMemBitWindowsOverlap read))

private def coreMemBitPathInvalidateConditions
    (path : CoreMemBitPath) (writes : List CoreMemBWin) : CoreMemBitPath :=
  { path with
    conditions := path.conditions.filter (fun condition =>
      !coreMemBitConditionOverwritten writes condition)
    selections := path.selections.filter fun entry =>
      !writes.any (fun w => entry.2.contains w.1) }

private def coreMemBitPathInvalidateConditionNames
    (path : CoreMemBitPath) (names : List String) : CoreMemBitPath :=
  { path with
    conditions := path.conditions.filter (fun condition =>
      !(condition.2.1.any (fun read => names.any (fun name => read.1 == name))))
    selections := path.selections.filter fun entry => !entry.2.any names.contains }

private def coreMemBitPathRememberCondition
    (path : CoreMemBitPath) (condition : PExpr) (reads : List CoreMemBWin) (value : Bool) : CoreMemBitPath :=
  { path with conditions := (condition, reads, value) ::
      path.conditions.filter (fun old => !(old.1 == condition)) }

def coreMemBitPathRead (path : CoreMemBitPath) (reads : List CoreMemBWin) : CoreMemBitPath :=
  { path with pending := path.pending ++ coreMemBitUnread path.written reads }

private def coreMemBitPathConditionBranches
    (env : CoreMemBitEnv) (path : CoreMemBitPath) (condition : PExpr) : List (Bool × CoreMemBitPath) :=
  let reads := coreMemBitExprReads env condition
  let base := coreMemBitPathRead path reads
  match path.conditions.find? (fun old => old.1 == condition) with
  | some old => [(old.2.2, base)]
  | none =>
      [(true, coreMemBitPathRememberCondition base condition reads true),
       (false, coreMemBitPathRememberCondition base condition reads false)]

def coreMemBitPathWrite (path : CoreMemBitPath)
    (writes mayWrites : List CoreMemBWin) : CoreMemBitPath :=
  let path := coreMemBitPathInvalidateConditions path mayWrites
  { path with written := writes ++ path.written, mayWritten := mayWrites ++ path.mayWritten }

def coreMemBitPathStep (env : IEnv) (path : CoreMemBitPath)
    (reads writes mayWrites : List CoreMemBWin) : CoreMemBitPath :=
  coreMemBitPathWrite (coreMemBitPathRead path reads) writes mayWrites

private def coreMemBitWindowUnion (xs ys : List CoreMemBWin) : List CoreMemBWin :=
  (xs ++ ys).eraseDups

private def coreMemBitWindowIntersect (xs ys : List CoreMemBWin) : List CoreMemBWin :=
  (CombGuard.interL xs ys).eraseDups

private theorem coreMemBitWindowIntersect_subset_both {xs ys : List CoreMemBWin} {n : String} {i : Nat}
    (h : CombGuard.InSet (coreMemBitWindowIntersect xs ys) n i) :
    CombGuard.InSet xs n i ∧ CombGuard.InSet ys n i :=
  CombGuard.inSet_interL.mp (by
    simpa [coreMemBitWindowIntersect, CombGuard.InSet, List.mem_eraseDups] using h)

private theorem coreMemBitWindowUnion_contains_both {xs ys : List CoreMemBWin} {n : String} {i : Nat} :
    (CombGuard.InSet xs n i → CombGuard.InSet (coreMemBitWindowUnion xs ys) n i) ∧
    (CombGuard.InSet ys n i → CombGuard.InSet (coreMemBitWindowUnion xs ys) n i) := by
  constructor
  · intro h
    simpa [coreMemBitWindowUnion, CombGuard.InSet, List.mem_eraseDups] using
      (CombGuard.inSet_append.mpr (Or.inl h))
  · intro h
    simpa [coreMemBitWindowUnion, CombGuard.InSet, List.mem_eraseDups] using
      (CombGuard.inSet_append.mpr (Or.inr h))

private def coreMemBitPathJoin (a b : CoreMemBitPath) : CoreMemBitPath :=
  { pending := coreMemBitWindowUnion a.pending b.pending,
    written := coreMemBitWindowIntersect a.written b.written,
    mayWritten := coreMemBitWindowUnion a.mayWritten b.mayWritten,
    conditions := [], selections := a.selections.filter b.selections.contains }

private theorem coreMemBitPathJoin_mayWritten_union (a b : CoreMemBitPath) {n : String} {i : Nat} :
    (CombGuard.InSet a.mayWritten n i →
      CombGuard.InSet (coreMemBitPathJoin a b).mayWritten n i) ∧
    (CombGuard.InSet b.mayWritten n i →
      CombGuard.InSet (coreMemBitPathJoin a b).mayWritten n i) := by
  simpa [coreMemBitPathJoin] using
    (coreMemBitWindowUnion_contains_both (xs := a.mayWritten) (ys := b.mayWritten) (n := n) (i := i))

private def coreMemBitJoinPaths : List CoreMemBitPath → List CoreMemBitPath
  | [] => []
  | p :: ps => [ps.foldl coreMemBitPathJoin p]

def coreMemBitPathViol? (path : CoreMemBitPath) : Option CoreMemBWin :=
  CombGuard.readsViol [] path.mayWritten path.pending

private def coreMemBitPathUnknownWidth? (env : IEnv) (path : CoreMemBitPath) : Option String :=
  (path.pending ++ path.written ++ path.mayWritten).findSome? (fun window =>
    if (coreMemBitWd env window.1).isNone then some window.1 else none)

/-! A path with no reported violation has no bit that is both pending from an
earlier read and written by the block.  This is the bit-set form of the
CombGuard2 rule and keeps the guard's exception explicit: a read is harmless
only when that bit was written earlier on the same path. -/
theorem coreMemBitPathViol_none_no_overlap (path : CoreMemBitPath)
    (h : coreMemBitPathViol? path = none) :
    ∀ n i, CombGuard.InSet path.pending n i → ¬ CombGuard.InSet path.mayWritten n i := by
  intro n i hr hw
  have hm : CombGuard.InSet [] n i :=
    CombGuard.readsViol_none (M := []) (A := path.mayWritten) (R := path.pending) h hr hw
  rcases hm with ⟨w, hw, _⟩
  cases hw

private def coreMemBitDisplay (w : CoreMemBWin) : String := w.1

/-! A blocking assignment to an indexed member also establishes the
value of that exact selection (§10.4.1). Keep only plain variable indices.
Their reads still count, and any write to an index invalidates the fact.
No particular cell is added to the definitely written bit set. -/
private def coreMemBitRememberSelection (env : CoreMemBitEnv) (path : CoreMemBitPath) :
    PLhs → CoreMemBitPath
  | .aggregateMember n steps =>
      let indices := steps.filterMap Prod.snd
      if !env.aggregates.isEmpty && !indices.isEmpty && indices.all (fun e =>
          match e with | .ident k => k != n | _ => false) then
        let key := PExpr.aggregateMember n steps
        { path with selections := (key, indices.flatMap coreMemSignalNames) ::
            path.selections.filter (fun x => x.1 != key) }
      else path
  | _ => path

private def coreMemBitValueReads (env : CoreMemBitEnv) (path : CoreMemBitPath)
    (value : PExpr) : List CoreMemBWin :=
  match value with
  | .aggregateMember _ steps =>
      if path.selections.any (fun x => x.1 == value) then coreMemBitPathReads env steps
      else coreMemBitExprReads env value
  | _ => coreMemBitExprReads env value

/-! Traverse all statements and case alternatives structurally. A loop
folds its entire certified iteration list. No sibling consumes a depth
allowance that could silently discard a later read or write. -/
mutual
private def coreMemBitPathsStmtAt (env : CoreMemBitEnv) (path : CoreMemBitPath)
    (stmt : PStmt) : List CoreMemBitPath :=
  match stmt with
    -- A static local is allocated and initialized at startup (§6.21).
    -- Encountering its declaration on a later activation writes no bits.
    | .localDecl _ _ _ => [path]
    | .automaticDecl name _ init =>
        [coreMemBitPathRead (coreMemBitPathInvalidateConditionNames path [name]) (init.toList.flatMap (fun x => coreMemBitExprReads env x))]
    | .blockingAssign name value | .nbaAssign name value =>
        [coreMemBitPathStep env path (coreMemBitValueReads env path value)
          [coreMemBitWhole env name] [coreMemBitWhole env name]]
    | .blockingAssignL target value =>
        let next := coreMemBitPathStep env path
          (coreMemBitLhsReads env target ++ coreMemBitValueReads env path value)
          (coreMemBitLhsWrites env target) (coreMemBitLhsMayWrites env target)
        [coreMemBitRememberSelection env next target]
    | .nbaAssignL target value =>
        [coreMemBitPathStep env path (coreMemBitLhsReads env target ++ coreMemBitValueReads env path value)
          (coreMemBitLhsWrites env target) (coreMemBitLhsMayWrites env target)]
    | .ifStmt cond yes none =>
        coreMemBitJoinPaths ((coreMemBitPathConditionBranches env path cond).flatMap (fun branch =>
          if branch.1 then coreMemBitPathsStmtAt env branch.2 yes else [branch.2]))
    | .ifStmt cond yes (some no) =>
        coreMemBitJoinPaths ((coreMemBitPathConditionBranches env path cond).flatMap (fun branch =>
          if branch.1 then coreMemBitPathsStmtAt env branch.2 yes
          else coreMemBitPathsStmtAt env branch.2 no))
    | .block body => coreMemBitPathsList env path body
    | .forLoop iterator initE condition step body =>
        let initPath := coreMemBitPathRead path (coreMemBitExprReads env initE)
        let condPath := coreMemBitPathRead (coreMemBitPathInvalidateConditionNames initPath [iterator])
          (coreMemBitExprReads env condition)
        let run := fun (values : List Int) =>
          values.foldl (init := [condPath]) fun paths value =>
            let iterEnv := { env with toIEnv := env.toIEnv.bindVal iterator value }
            paths.flatMap fun p =>
              let iterPath := coreMemBitPathInvalidateConditionNames p [iterator]
              (coreMemBitPathsStmtAt iterEnv iterPath body).map fun next =>
                coreMemBitPathRead (coreMemBitPathInvalidateConditionNames next [iterator])
                  (coreMemBitExprReads iterEnv step)
        let fallback :=
          -- If neither loop evaluator can produce a certified trace, keep
          -- the iterator unbound.  A bound such as `i = 0` would turn a
          -- runtime-index target into one definite cell and miss a later
          -- iteration's write.
          let bodyPath := coreMemBitPathsStmtAt env condPath body
          [condPath] ++ bodyPath.map (fun p => coreMemBitPathRead
            (coreMemBitPathInvalidateConditionNames p [iterator]) (coreMemBitExprReads env step))
        match forValues2Route env iterator initE condition step with
        | .ok values => run values
        | .unsupported _ | .timeout =>
            -- A certified unbounded trace is equivalent to the exact route
            -- even when the exact evaluator rejects the source type, such as
            -- a non-negative unsigned loop bound.  Use it to retain safe
            -- constant-bound loops.  Uncertified traces take the conservative
            -- unbound fallback above.
            match forValues2 env iterator initE condition step with
            | .ok values =>
                if forLoopCert env iterator initE condition step then
                  run values
                else fallback
            | .unsupported _ | .timeout => fallback
    | .caseStmt subject items none _ _ =>
        let base := coreMemBitPathRead path (coreMemBitExprReads env subject)
        coreMemBitJoinPaths (base :: coreMemBitCasePaths env base items)
    | .caseStmt subject items (some defaultBody) _ _ =>
        let base := coreMemBitPathRead path (coreMemBitExprReads env subject)
        coreMemBitJoinPaths (coreMemBitPathsStmtAt env base defaultBody ++
          coreMemBitCasePaths env base items)
    | .unsupported _ _ => [path]
termination_by structural stmt

private def coreMemBitPathsList (env : CoreMemBitEnv) (path : CoreMemBitPath) :
    List PStmt → List CoreMemBitPath
  | [] => [path]
  | stmt :: rest =>
      (coreMemBitPathsStmtAt env path stmt).flatMap (fun next =>
        coreMemBitPathsList env next rest)
termination_by structural stmts => stmts

private def coreMemBitCasePaths (env : CoreMemBitEnv) (path : CoreMemBitPath) :
    List (List PExpr × PStmt) → List CoreMemBitPath
  | [] => []
  | item :: rest =>
      let pattern := coreMemBitPathRead path (item.1.flatMap (fun x => coreMemBitExprReads env x))
      coreMemBitPathsStmtAt env pattern item.2 ++ coreMemBitCasePaths env path rest
termination_by structural items => items
end

-- Keep the existing proof interface. The walk no longer needs fuel.
private def coreMemBitPathsStmt (_fuel : Nat) (env : IEnv) :=
  coreMemBitPathsStmtAt ⟨env, []⟩

/-! The source-shaped memory guard feeds the same admitted-body simulation
    theorem as the `Stmt2` route.  The first conjunct is the bit-set fact
    established by this walk.  Keeping it in the theorem statement makes the
    simulation obligation depend on the new guard invariant rather than merely
    restating `runCombProcess2_alwaysComb_idem_of_admits`. -/
theorem coreMemBitGuard_simulation_idem
    {env : IEnv} {elems : List (String × Nat)} {body : PStmt}
    {wd : String → Option Nat} {st r : SvState} {f : Nat}
    (hadm : (instStmt2 env elems body).combAdmits wd = true)
    (hpaths : ∀ path ∈ coreMemBitPathsStmt 256 env
      { pending := [], written := [], mayWritten := [], conditions := [] } body,
      coreMemBitPathViol? path = none)
    (hs : CombGuard.Shaped wd st)
    (h : runCombProcess2 f st (.alwaysComb (instStmt2 env elems body)) = .ok r) :
    (∀ path ∈ coreMemBitPathsStmt 256 env
      { pending := [], written := [], mayWritten := [], conditions := [] } body,
      ∀ n i, CombGuard.InSet path.pending n i →
        ¬ CombGuard.InSet path.mayWritten n i) ∧
      runCombProcess2 f r (.alwaysComb (instStmt2 env elems body)) = .ok r := by
  constructor
  · intro path hpath
    exact coreMemBitPathViol_none_no_overlap path (hpaths path hpath)
  · exact runCombProcess2_alwaysComb_idem_of_admits hadm hs h

private theorem coreMemBitFindSome_none_of_mem {α β : Type} (f : α → Option β)
    (xs : List α) (h : xs.findSome? f = none) : ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      simp only [List.findSome?_cons] at h
      cases hf : f y with
      | none =>
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hf
          · exact ih (by simpa [hf] using h) x hx
      | some z => simp [hf] at h

/-! Window-aware read-before-write flow for the `always_comb` admission guard.
   Root-name flow is still used by the scheduler's dependency checks, but the
   self-read rule must distinguish disjoint cells of an unpacked memory or
   packed array.  Concrete indices are compared by `coreMemLhsMayOverlap`; an
   unknown index remains conservatively overlapping. -/
mutual

def coreMemExprReadLhss : PExpr → List PLhs
  | .ident name => [.ident name]
  | .arrayElem name indices =>
      .arrayElem name indices :: coreMemExprReadLhssList indices
  | .arrayPart name indices mode a b =>
      .arrayPart name indices mode a b ::
        (coreMemExprReadLhssList indices ++ coreMemExprReadLhss a ++
          coreMemExprReadLhss b)
  | .bitSel (.ident name) index =>
      .bitSel name index :: coreMemExprReadLhss index
  | .partSel (.ident name) msb lsb =>
      .partSel name msb lsb :: (coreMemExprReadLhss msb ++ coreMemExprReadLhss lsb)
  | .bitSel (.arrayElem name indices) bit =>
      .arrayBitSel name indices bit ::
        (coreMemExprReadLhssList indices ++ coreMemExprReadLhss bit)
  | .bitSel a b => coreMemExprReadLhss a ++ coreMemExprReadLhss b
  | .aggregateMember name path => [.aggregateMember name path]
  | .packageAggElem _ _ _ => []
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => coreMemExprReadLhss a
  | .binary _ a b | .repl a b => coreMemExprReadLhss a ++ coreMemExprReadLhss b
  | .partSel a b c | .ternary a b c =>
      coreMemExprReadLhss a ++ coreMemExprReadLhss b ++ coreMemExprReadLhss c
  | .concat xs | .functionCall _ xs => coreMemExprReadLhssList xs
  | .lit _ | .fill _ | .paramRef .. | .genvarRef _ | .enumRef ..
  | .int _ | .typeBits .. | .unsupported .. => []

def coreMemExprReadLhssList : List PExpr → List PLhs
  | [] => []
  | expr :: rest => coreMemExprReadLhss expr ++ coreMemExprReadLhssList rest

def coreMemLhsIndexReadLhss : PLhs → List PLhs
  | .ident _ => []
  | .bitSel _ index => coreMemExprReadLhss index
  | .partSel _ msb lsb => coreMemExprReadLhss msb ++ coreMemExprReadLhss lsb
  | .concat parts => parts.flatMap coreMemLhsIndexReadLhss
  | .arrayElem _ indices | .arrayPart _ indices .. =>
      coreMemExprReadLhssList indices
  | .arrayBitSel _ indices bit =>
      coreMemExprReadLhssList indices ++ coreMemExprReadLhss bit
  | .aggregateMember _ path =>
      (path.filterMap (fun step => step.2)).flatMap coreMemExprReadLhss
termination_by e => sizeOf e

def coreMemLhsCommonWrites : List (List PLhs) → List PLhs
  | [] => []
  | writes :: rest =>
      writes.filter (fun lhs => rest.all (fun branch =>
        branch.any (coreMemLhsMayOverlap lhs)))

def coreMemStmtReadBeforeWritesLhsFromEnv (env : IEnv) (written : List PLhs) :
    PStmt → List PLhs × List PLhs
  | .localDecl name _ init =>
      ((init.toList.flatMap coreMemExprReadLhss).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs)), .ident name :: written)
  | .automaticDecl _ _ init =>
      ((init.toList.flatMap coreMemExprReadLhss).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs)), written)
  | .blockingAssign name value | .nbaAssign name value =>
      ((coreMemExprReadLhss value).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs)), .ident name :: written)
  | .blockingAssignL target value | .nbaAssignL target value =>
      let reads := coreMemLhsIndexReadLhss target ++ coreMemExprReadLhss value
      (reads.filter (fun lhs => !written.any (coreMemLhsMayOverlap lhs)), target :: written)
  | .ifStmt cond yes none =>
      let condReads := (coreMemExprReadLhss cond).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let (yesReads, _) := coreMemStmtReadBeforeWritesLhsFromEnv env written yes
      (condReads ++ yesReads, written)
  | .ifStmt cond yes (some no) =>
      let condReads := (coreMemExprReadLhss cond).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let (yesReads, yesWrites) := coreMemStmtReadBeforeWritesLhsFromEnv env written yes
      let (noReads, noWrites) := coreMemStmtReadBeforeWritesLhsFromEnv env written no
      (condReads ++ yesReads ++ noReads,
        coreMemLhsCommonWrites [yesWrites, noWrites])
  | .block body => coreMemStmtReadBeforeWritesLhsListFromEnv env written body
  | .forLoop iterator initE condition step body =>
      let initReads := (coreMemExprReadLhss initE).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let condReads := (coreMemExprReadLhss condition).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let stepReads := (coreMemExprReadLhss step).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let loopEnv := match evalInt env initE with
        | .ok i => env.bindVal iterator i
        | .error _ => env
      let runsOnce := match procConditionInt loopEnv condition with
        | .ok v => v != 0
        | .error _ => false
      let (bodyReads, bodyWrites) :=
        coreMemStmtReadBeforeWritesLhsFromEnv loopEnv written body
      (initReads ++ condReads ++ stepReads ++ bodyReads,
        if runsOnce then bodyWrites else written)
  | .caseStmt subject items none _ _ =>
      let subjectReads := (coreMemExprReadLhss subject).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let itemReads := coreMemCaseReadBeforeWritesLhsFromEnv env written items
      (subjectReads ++ itemReads.1, written)
  | .caseStmt subject items (some defaultBody) _ _ =>
      let subjectReads := (coreMemExprReadLhss subject).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let itemReads := coreMemCaseReadBeforeWritesLhsFromEnv env written items
      let (defaultReads, defaultWrites) :=
        coreMemStmtReadBeforeWritesLhsFromEnv env written defaultBody
      let commonWrites := if items.isEmpty then defaultWrites
        else coreMemLhsCommonWrites [defaultWrites, itemReads.2]
      (subjectReads ++ itemReads.1 ++ defaultReads, commonWrites)
  | .unsupported _ _ => ([], written)

def coreMemStmtReadBeforeWritesLhsListFromEnv (env : IEnv) (written : List PLhs) :
    List PStmt → List PLhs × List PLhs
  | [] => ([], written)
  | stmt :: rest =>
      let (reads, written') := coreMemStmtReadBeforeWritesLhsFromEnv env written stmt
      let (restReads, restWritten) :=
        coreMemStmtReadBeforeWritesLhsListFromEnv env written' rest
      (reads ++ restReads, restWritten)

def coreMemCaseReadBeforeWritesLhsFromEnv (env : IEnv) (written : List PLhs) :
    List (List PExpr × PStmt) → List PLhs × List PLhs
  | [] => ([], [])
  | item :: rest =>
      let patternReads := (coreMemExprReadLhssList item.1).filter
        (fun lhs => !written.any (coreMemLhsMayOverlap lhs))
      let (bodyReads, bodyWrites) :=
        coreMemStmtReadBeforeWritesLhsFromEnv env written item.2
      let (restReads, restWrites) :=
        coreMemCaseReadBeforeWritesLhsFromEnv env written rest
      (patternReads ++ bodyReads ++ restReads,
        if rest.isEmpty then bodyWrites
        else coreMemLhsCommonWrites [bodyWrites, restWrites])

end

def coreMemResolveIndex (env : IEnv) (e : PExpr) : PExpr :=
  match evalInt env e with
  | .ok v => .int v
  | .error _ => e

def coreMemResolveLhsIndices (env : IEnv) : PLhs → PLhs
  | .ident name => .ident name
  | .bitSel name index => .bitSel name (coreMemResolveIndex env index)
  | .partSel name msb lsb =>
      .partSel name (coreMemResolveIndex env msb) (coreMemResolveIndex env lsb)
  | .concat parts => .concat (parts.map (coreMemResolveLhsIndices env))
  | .arrayElem name indices => .arrayElem name (indices.map (coreMemResolveIndex env))
  | .arrayPart name indices mode a b =>
      .arrayPart name (indices.map (coreMemResolveIndex env)) mode
        (coreMemResolveIndex env a) (coreMemResolveIndex env b)
  | .arrayBitSel name indices bit =>
      .arrayBitSel name (indices.map (coreMemResolveIndex env)) (coreMemResolveIndex env bit)
  | .aggregateMember name path =>
      .aggregateMember name (path.map fun (field, index) =>
        (field, index.map (coreMemResolveIndex env)))
termination_by e => sizeOf e

def coreMemLhsDebug (lhs : PLhs) : String :=
  match lhs with
  | .ident name => name
  | .arrayElem name indices => s!"{name}[{repr indices}]"
  | .arrayBitSel name indices bit => s!"{name}[{repr indices}][{repr bit}]"
  | .arrayPart name indices _ _ _ => s!"{name}[{repr indices}]"
  | .bitSel name index => s!"{name}[{repr index}]"
  | .partSel name msb lsb => s!"{name}[{repr msb}:{repr lsb}]"
  | .aggregateMember name _ => name
  | .concat _ => "<concat>"

private def coreMemBodySelfReadViol (env : CoreMemBitEnv) (body : PStmt) : Option String :=
  let paths := coreMemBitPathsStmtAt env
    { pending := [], written := [], mayWritten := [], conditions := [] } body
  match paths.findSome? (coreMemBitPathUnknownWidth? env) with
  | some name => some name
  | none => (paths.findSome? coreMemBitPathViol?).map coreMemBitDisplay

def coreMemCombSelfReadViolEnv (env : IEnv) : List PProcess → Option String
  | [] => none
  | .alwaysComb body :: rest =>
      coreMemBodySelfReadViol ⟨env, []⟩ body <|> coreMemCombSelfReadViolEnv env rest
  | _ :: rest => coreMemCombSelfReadViolEnv env rest

theorem coreMemBitGuard_paths_none
    {env : IEnv} {body : PStmt}
    (hguard : coreMemCombSelfReadViolEnv env [.alwaysComb body] = none) :
    ∀ path ∈ coreMemBitPathsStmt 256 env
      { pending := [], written := [], mayWritten := [], conditions := [] } body,
      coreMemBitPathViol? path = none := by
  unfold coreMemCombSelfReadViolEnv coreMemBodySelfReadViol at hguard
  let paths := coreMemBitPathsStmt 256 env
    { pending := [], written := [], mayWritten := [], conditions := [] } body
  change ((match paths.findSome? (coreMemBitPathUnknownWidth? env) with
    | some name => some name
    | none => (paths.findSome? coreMemBitPathViol?).map coreMemBitDisplay) <|>
      coreMemCombSelfReadViolEnv env []) = none at hguard
  cases hu : paths.findSome? (coreMemBitPathUnknownWidth? env) with
  | some name => rw [hu] at hguard; contradiction
  | none =>
      cases hv : paths.findSome? coreMemBitPathViol? with
      | some window => rw [hu] at hguard; simp only [hv] at hguard; contradiction
      | none =>
          exact coreMemBitFindSome_none_of_mem coreMemBitPathViol? paths hv

theorem coreMemBitGuard_simulation_idem_of_guard
    {env : IEnv} {elems : List (String × Nat)} {body : PStmt}
    {wd : String → Option Nat} {st r : SvState} {f : Nat}
    (hguard : coreMemCombSelfReadViolEnv env [.alwaysComb body] = none)
    (hadm : (instStmt2 env elems body).combAdmits wd = true)
    (hs : CombGuard.Shaped wd st)
    (h : runCombProcess2 f st (.alwaysComb (instStmt2 env elems body)) = .ok r) :
    (∀ path ∈ coreMemBitPathsStmt 256 env
      { pending := [], written := [], mayWritten := [], conditions := [] } body,
      ∀ n i, CombGuard.InSet path.pending n i →
        ¬ CombGuard.InSet path.mayWritten n i) ∧
      runCombProcess2 f r (.alwaysComb (instStmt2 env elems body)) = .ok r := by
  exact coreMemBitGuard_simulation_idem hadm
    (coreMemBitGuard_paths_none hguard) hs h

def coreMemReactiveReadBeforeWrites : PProcess → List String
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body =>
      (coreMemStmtReadBeforeWritesFrom [] body).1
  | _ => []

def coreMemReactiveProc : PProcess → Bool
  | .alwaysComb _ | .alwaysLatch _ | .alwaysImplicit _ => true
  | _ => false

def coreMemReactiveWrites : PProcess → List String
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body => coreMemStmtWrites body
  | _ => []

/-! `always_comb` and `always_latch` are settled together by the canonical
quiescence pass below. A continuous assignment between two such activations
therefore remains source-shaped and executable. Plain implicit-event bodies
run in the separate Active-region pass, so a reactive-to-assignment-to-implicit
chain remains outside this zero-delay profile. -/
def coreMemSeparateReactiveProc : PProcess → Bool
  | .alwaysImplicit _ => true
  | _ => false

def coreMemReactiveReads : PProcess → List String
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body => coreMemStmtReadNames body
  | _ => []

/-! An unsupported statement in a process is retained when Slang cannot lower
its source-shaped operation. The canonical E process evaluator has no
operation for such a statement and previously treated it as an empty
activation, returning x for every downstream read. Refuse every unsupported
process statement at admission instead of allowing that silent approximation.
The parser kind is retained only in the refusal message (IEEE 1800-2023
§§10.3 and 11.5.1). -/
mutual
def coreMemUnsupportedStmt : PStmt → Option String
  | .unsupported kind _ =>
      match classifySimulationTask kind with
      | .severity | .terminate => none
      | .other => some kind
  | .ifStmt _ yes none => coreMemUnsupportedStmt yes
  | .ifStmt _ yes (some no) =>
      (coreMemUnsupportedStmt yes).orElse (fun _ => coreMemUnsupportedStmt no)
  | .block body => coreMemUnsupportedStmtList body
  | .forLoop _ _ _ _ body => coreMemUnsupportedStmt body
  | .caseStmt _ items none _ _ => coreMemUnsupportedCase items
  | .caseStmt _ items (some defaultBody) _ _ =>
      (coreMemUnsupportedCase items).orElse (fun _ => coreMemUnsupportedStmt defaultBody)
  | _ => none

def coreMemUnsupportedStmtList : List PStmt → Option String
  | [] => none
  | stmt :: rest => (coreMemUnsupportedStmt stmt).orElse (fun _ => coreMemUnsupportedStmtList rest)

def coreMemUnsupportedCase : List (List PExpr × PStmt) → Option String
  | [] => none
  | item :: rest => (coreMemUnsupportedStmt item.2).orElse (fun _ => coreMemUnsupportedCase rest)

def coreMemUnsupportedProcViol : List PProcess → Option String
  | [] => none
  | .alwaysFF _ body :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | .alwaysFFNegedge _ body :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | .alwaysPlain _ body :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | .alwaysFFR _ _ body _ :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | .alwaysComb body :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | .alwaysLatch body :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | .alwaysImplicit body :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | .alwaysEvent _ body :: rest =>
      (coreMemUnsupportedStmt body).orElse (fun _ => coreMemUnsupportedProcViol rest)
  | _ :: rest => coreMemUnsupportedProcViol rest
end

/-! A self-read in an `always_comb` body is outside canonical E's atomic
activation profile. IEEE 1800-2023 §9.2.2.2.1 removes variables written by
the body from its implicit sensitivity list, while startup still executes the
body once. The value observed by a read-before-write can therefore depend on
the simulator's startup/update ordering. Canonical E refuses this shape rather
than iterating to a fixed point or selecting one simulator ordering. -/
def coreMemCombSelfReadViol : List PProcess → Option String
  | [] => none
  | .alwaysComb body :: rest =>
      let reads := (coreMemStmtReadBeforeWritesFrom [] body).1
      let writes := coreMemStmtWrites body
      match reads.find? (fun name => writes.contains name) with
      | some name => some name
      | none => coreMemCombSelfReadViol rest
  | _ :: rest => coreMemCombSelfReadViol rest

/-! `always_latch` has the same implicit-sensitivity exclusion for variables
written by its process as `always_comb`, under IEEE 1800-2023 §9.2.2.3. Keep
its refusal separate so the diagnostic names the source construct. -/
def coreMemLatchSelfReadViol (processes : List PProcess)
    (env : IEnv := {}) (aggregates : List CoreMemAggDecl := []) : Option String :=
  match processes with
  | [] => none
  | .alwaysLatch body :: rest =>
      let reads := (coreMemStmtReadBeforeWritesFrom [] body).1
      let writes := coreMemStmtWrites body
      match reads.find? (fun name => writes.contains name) with
      | some name => some name
      | none =>
          -- Aggregate reads can make a latch ready again in runCombAtMode.
          -- A sibling write must not mask a pending read during reactivation
          -- (§10.4.1). Packed-only latches use change detection and can
          -- observe the old value of a slice once per activation.
          let names := coreMemStmtReadNames body
          if aggregates.any (fun d => names.contains d.source.name) then
            let widths := aggregates.filterMap fun d => d.ty.bitWidth?.map (d.source.name, ·)
            coreMemBodySelfReadViol ⟨{ env with widths := widths ++ env.widths }, aggregates⟩ body
              <|> coreMemLatchSelfReadViol rest env aggregates
          else coreMemLatchSelfReadViol rest env aggregates
  | _ :: rest => coreMemLatchSelfReadViol rest env aggregates

/-! An explicit event control re-arms after a process returns to the Active
region. A blocking write to a name that the same body read before writing is
therefore a self-trigger when that name is listed in the event control
(IEEE 1800-2023 §9.4.2). NBA writes are committed in the NBA region and are
handled by the existing quiescence pass. -/
def coreMemEventSelfReadViol : List PProcess → Option String
  | [] => none
  | (.alwaysEvent events body) :: rest =>
      let reads := (coreMemStmtReadBeforeWritesFrom [] body).1
      let blockingWrites := coreMemStmtBlockingWrites body
      match reads.find? (fun name =>
        blockingWrites.contains name && events.any (fun e => e.signal == name)) with
      | some name => some name
      | none => coreMemEventSelfReadViol rest
  | _ :: rest => coreMemEventSelfReadViol rest

/-! An explicit level event list can wake a reader in the same active region as
an `always_comb` writer that computes the value being read.  If the list also
wakes that writer through one of the writer's inputs, IEEE 1800-2023 §§9.2.2.2
and 9.4.2 leave the relative activation order open.  Canonical E has no
event-queue relation for this case, so retain the source-shaped design as a
loud refusal instead of selecting one order. -/
def coreMemLevelEventReactivePair : PProcess → PProcess → Bool
  | .alwaysEvent events body, p =>
      match p with
      | .alwaysComb writer | .alwaysLatch writer | .alwaysImplicit writer =>
          events.any (fun e => e.edge == .any) &&
            (coreMemStmtWrites writer).any (fun name =>
              (coreMemStmtReadNames body).contains name) &&
            events.any (fun e => (coreMemStmtReadNames writer).contains e.signal)
      | _ => false
  | _, _ => false

def coreMemLevelEventReactiveAt (p : PProcess) : List PProcess → Bool
  | [] => false
  | q :: rest => coreMemLevelEventReactivePair p q ||
      coreMemLevelEventReactiveAt p rest

def coreMemLevelEventReactiveViol : List PProcess → Bool
  | [] | [_] => false
  | p :: rest => coreMemLevelEventReactiveAt p rest ||
      coreMemLevelEventReactiveViol rest

def coreMemLevelEventReactiveViolReport (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  if coreMemLevelEventReactiveViol (d.processes ++ generated) then
    some ("Schedule:level-event",
      "IEEE 1800-2023 §§9.2.2.2/9.4.2 leave the order of a level-event reader and a reactive writer open; canonical E refuses the schedule-dependent activation")
  else none

def coreMemHasEventProcess : List PProcess → Bool
  | [] => false
  | .alwaysEvent _ _ :: _ => true
  | _ :: rest => coreMemHasEventProcess rest

/-! Static block-local declarations are allocated in the same scalar store as
their enclosing process. Automatic declarations stay in the activation-local
environment and are therefore absent from this design-level declaration list. -/
mutual
def coreMemLocalDeclsStmt : PStmt → List PDecl
  | .localDecl name width init =>
      [{ name,
         type := .packed [{ msb := .int (Int.ofNat (width - 1)),
                            lsb := .int 0 }] (some width),
         init }]
  | .automaticDecl _ _ _ => []
  | .block body => coreMemLocalDeclsList body
  | .ifStmt _ yes none => coreMemLocalDeclsStmt yes
  | .ifStmt _ yes (some no) => coreMemLocalDeclsStmt yes ++ coreMemLocalDeclsStmt no
  | .forLoop _ _ _ _ body => coreMemLocalDeclsStmt body
  | .caseStmt _ items none _ _ => coreMemLocalDeclsCase items
  | .caseStmt _ items (some defaultBody) _ _ =>
      coreMemLocalDeclsCase items ++ coreMemLocalDeclsStmt defaultBody
  | _ => []

def coreMemLocalDeclsList : List PStmt → List PDecl
  | [] => []
  | stmt :: rest => coreMemLocalDeclsStmt stmt ++ coreMemLocalDeclsList rest

def coreMemLocalDeclsCase : List (List PExpr × PStmt) → List PDecl
  | [] => []
  | item :: rest => coreMemLocalDeclsStmt item.2 ++ coreMemLocalDeclsCase rest

def coreMemLocalDeclsProc : PProcess → List PDecl
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body
  | .alwaysEvent _ body | .alwaysFFR _ _ body _ | .initial body =>
      coreMemLocalDeclsStmt body
  | _ => []
end

/-! Automatic procedural declarations have activation-local storage and are
not part of the design-level scalar declaration list.  The self-read guard
still needs their declared widths to compare bit sets.  Keep this side table
separate from `coreMemLocalDeclsProc`, so adding the widths cannot change the
stored design or its execution environment. -/
mutual
def coreMemAutomaticWidthsStmt : PStmt → List (String × Nat)
  | .automaticDecl name width _ => [(name, width)]
  | .block body => coreMemAutomaticWidthsList body
  | .ifStmt _ yes none => coreMemAutomaticWidthsStmt yes
  | .ifStmt _ yes (some no) =>
      coreMemAutomaticWidthsStmt yes ++ coreMemAutomaticWidthsStmt no
  | .forLoop _ _ _ _ body => coreMemAutomaticWidthsStmt body
  | .caseStmt _ items none _ _ => coreMemAutomaticWidthsCase items
  | .caseStmt _ items (some defaultBody) _ _ =>
      coreMemAutomaticWidthsCase items ++ coreMemAutomaticWidthsStmt defaultBody
  | _ => []

def coreMemAutomaticWidthsList : List PStmt → List (String × Nat)
  | [] => []
  | stmt :: rest =>
      coreMemAutomaticWidthsStmt stmt ++ coreMemAutomaticWidthsList rest

def coreMemAutomaticWidthsCase : List (List PExpr × PStmt) → List (String × Nat)
  | [] => []
  | item :: rest =>
      coreMemAutomaticWidthsStmt item.2 ++ coreMemAutomaticWidthsCase rest

def coreMemAutomaticWidthsProc : PProcess → List (String × Nat)
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body
  | .alwaysEvent _ body | .alwaysFFR _ _ body _ | .initial body =>
      coreMemAutomaticWidthsStmt body
  | _ => []
end

def coreMemReactiveLaterWrites : List PProcess → List String
  | [] => []
  | p :: rest =>
      (if coreMemReactiveProc p then coreMemReactiveWrites p else []) ++
        coreMemReactiveLaterWrites rest

def coreMemFirstReadIn : List String → List String → Option String
  | [], _ => none
  | name :: rest, targets =>
      if targets.contains name then some name else coreMemFirstReadIn rest targets

def coreMemReactiveDependencyViol : List PProcess → Option String
  | [] => none
  | p :: rest =>
      if coreMemReactiveProc p then
        let targets := coreMemReactiveWrites p ++ coreMemReactiveLaterWrites rest
        match coreMemFirstReadIn (coreMemReactiveReadBeforeWrites p) targets with
        | some name => some name
        | none => coreMemReactiveDependencyViol rest
      else coreMemReactiveDependencyViol rest

def coreMemAssignReactiveChainViolAt (all : List PProcess) : List PProcess → Option String
  | [] => none
  | p :: rest =>
      match p with
      | .assign target value =>
          let reactiveWrites := all.flatMap fun q =>
            if coreMemReactiveProc q then coreMemReactiveWrites q else []
          let readNames := coreMemSignalNames value
          if readNames.any (fun name => reactiveWrites.contains name) then
            let downstream := all.any fun q =>
              coreMemSeparateReactiveProc q &&
                (coreMemReactiveReads q).any (fun name => name == target)
            if downstream then some target else coreMemAssignReactiveChainViolAt all rest
          else coreMemAssignReactiveChainViolAt all rest
      | .assignL target value =>
          let targetName := target.name
          let reactiveWrites := all.flatMap fun q =>
            if coreMemReactiveProc q then coreMemReactiveWrites q else []
          let readNames := coreMemSignalNames value
          if readNames.any (fun name => reactiveWrites.contains name) then
            let downstream := all.any fun q =>
              coreMemSeparateReactiveProc q &&
                (coreMemReactiveReads q).any (fun name => name == targetName)
            if downstream then some targetName else coreMemAssignReactiveChainViolAt all rest
          else coreMemAssignReactiveChainViolAt all rest
      | _ => coreMemAssignReactiveChainViolAt all rest

def coreMemAssignReactiveChainViol (processes : List PProcess) : Option String :=
  coreMemAssignReactiveChainViolAt processes processes

def coreMemCombDependencyViol (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  let processes := d.processes ++ generated
  match coreMemReactiveDependencyViol processes with
  | none =>
      match coreMemAssignReactiveChainViol processes with
      | none => none
      | some name =>
          some ("Comb:dependency-order",
            s!"9.2.2.2/9.4.2.2/10.3: reactive output reaches continuous assignment '{name}' and a downstream reactive process; canonical E settles assignments before reactive activation and has no fixed-point scheduler")
  | some name =>
      some ("Comb:dependency-order",
        s!"9.2.2.2/9.4.2.2: reactive process reads '{name}' from itself or a later reactive process; canonical E has no fixed-point scheduler")


/-! ## Schedule obligations (issue 13)

The offending signal of the two gated scheduling checks, and the obligation
list an admitted design carries.  The obligation is present exactly when the
retained check fires (it is built from the retained report function); the
signal functions only name it. -/

/-- The shared signal that makes `coreMemPreemptiveBlockingPair p q` true: the
first blocking write of the exposing reactive process that the other process
reads.  It is `some` exactly when the retained pair check fires
(`coreMemPreemptiveBlockingPairSignal_isSome`); `"?"` would only appear if the
search disagreed with the check, which `#guard`s below rule out on the issue's
designs. -/
def coreMemPreemptiveBlockingPairSignal (p q : PProcess) : Option String :=
  if coreMemPreemptiveBlockingPair p q then
    let pWrites := coreMemProcBlockingWrites p
    let qWrites := coreMemProcBlockingWrites q
    let pExposes := coreMemPProcessReactive p && pWrites.length > 1
    let fromP := if pExposes then
        pWrites.find? (fun name => (coreMemPProcessAllReadNames q).contains name)
      else none
    some <| match fromP with
      | some name => name
      | none =>
          (qWrites.find? (fun name => (coreMemPProcessAllReadNames p).contains name)).getD "?"
  else none

def coreMemPreemptiveBlockingSignalAt (p : PProcess) : List PProcess → Option String
  | [] => none
  | q :: rest =>
      match coreMemPreemptiveBlockingPairSignal p q with
      | some name => some name
      | none => coreMemPreemptiveBlockingSignalAt p rest

/-- The offending signal of the first pair `coreMemPreemptiveBlockingViol` finds. -/
def coreMemPreemptiveBlockingSignal : List PProcess → Option String
  | [] | [_] => none
  | p :: rest =>
      match coreMemPreemptiveBlockingSignalAt p rest with
      | some name => some name
      | none => coreMemPreemptiveBlockingSignal rest

theorem coreMemPreemptiveBlockingPairSignal_isSome (p q : PProcess) :
    (coreMemPreemptiveBlockingPairSignal p q).isSome = coreMemPreemptiveBlockingPair p q := by
  unfold coreMemPreemptiveBlockingPairSignal
  cases coreMemPreemptiveBlockingPair p q <;> rfl

theorem coreMemPreemptiveBlockingSignalAt_isSome (p : PProcess) (qs : List PProcess) :
    (coreMemPreemptiveBlockingSignalAt p qs).isSome = coreMemPreemptiveBlockingViolAt p qs := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
      unfold coreMemPreemptiveBlockingSignalAt coreMemPreemptiveBlockingViolAt
      rw [← coreMemPreemptiveBlockingPairSignal_isSome, ← ih]
      cases coreMemPreemptiveBlockingPairSignal p q <;> rfl

/-- The signal is named exactly when the retained check fires. -/
theorem coreMemPreemptiveBlockingSignal_isSome (ps : List PProcess) :
    (coreMemPreemptiveBlockingSignal ps).isSome = coreMemPreemptiveBlockingViol ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      cases rest with
      | nil => rfl
      | cons q rest' =>
          unfold coreMemPreemptiveBlockingSignal coreMemPreemptiveBlockingViol
          rw [← coreMemPreemptiveBlockingSignalAt_isSome, ← ih]
          cases coreMemPreemptiveBlockingSignalAt p (q :: rest') <;> rfl

/-- The design-internal event source `coreMemTimeZeroEventSourceViol` names. -/
def coreMemTimeZeroEventSourceSignal (d : PDesign) (generated : List PProcess) :
    Option String :=
  let processes := d.processes ++ generated
  match coreMemFirstRepeatedEventSource (coreMemEventSources processes) processes with
  | some source => some source
  | none => coreMemFirstTimeZeroEventSourceFor d (coreMemEventSources processes) processes

/-! ### Process read/write/trigger sets (issue 13; the helpers of the obligation definition below)

What a process of the executor's list reads, writes and waits on, and the
combinational cone closures; `coreMemScheduleObligations` below is defined over these. -/

/-- A process paired with its index in the instantiated process list. -/
def coreMemIndexed {α : Type} : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, i => (i, x) :: coreMemIndexed xs (i + 1)

mutual
/-- Every root a target writes; a concatenation target writes each part's root
(continuous concatenation targets are admitted, IEEE 1800-2023 §10.3). -/
def coreMemLhsRootsAll : PLhs → List String
  | .concat parts => coreMemLhsRootsList parts
  | lhs => [coreMemLhsRoot lhs]

def coreMemLhsRootsList : List PLhs → List String
  | [] => []
  | lhs :: rest => coreMemLhsRootsAll lhs ++ coreMemLhsRootsList rest
end

/-- The names a statement body writes, every root of every target. -/
def coreMemBodyWriteNames (body : PStmt) : List String :=
  (coreMemStmtWrites body ++ (coreMemStmtWriteLhss body).flatMap coreMemLhsRootsAll).filter
    (· != "")

/-- What a process reads: its body's reads, an assignment's or a primitive's
operands and target selects (the event controls are `eventList`). -/
def CoreMemProc.readNames : CoreMemProc → List String
  | .edge p => coreMemStmtReadNames p.body
  | .assign target value => coreMemLhsReadNames target ++ coreMemSignalNames value
  | .primitive _ target inputs => coreMemLhsReadNames target ++ coreMemSignalNamesList inputs
  | .initial body | .comb body | .implicit body | .latch body | .event _ body =>
      coreMemStmtReadNames body
  | .unsupported _ _ => []

/-- What a process writes (every root of every target). -/
def CoreMemProc.writeNames : CoreMemProc → List String
  | .edge p => coreMemBodyWriteNames p.body
  | .assign target _ | .primitive _ target _ => (coreMemLhsRootsAll target).filter (· != "")
  | .initial body | .comb body | .implicit body | .latch body | .event _ body =>
      coreMemBodyWriteNames body
  | .unsupported _ _ => []

/-- The blocking writes of a procedural body (a continuous driver has none). -/
def CoreMemProc.blockingWrites : CoreMemProc → List String
  | .edge p => coreMemStmtBlockingWrites p.body
  | .initial body | .comb body | .implicit body | .latch body | .event _ body =>
      coreMemStmtBlockingWrites body
  | _ => []

/-- The event controls of a process: (signal, edge), an edge process's clock and
asynchronous reset included. -/
def CoreMemProc.eventList : CoreMemProc → List (String × PEventEdge)
  | .edge p =>
      (p.clock, match p.edge with | .negedge => PEventEdge.negedge | _ => PEventEdge.posedge) ::
        match p.reset with
        | none => []
        | some r => [(r, if p.resetHigh then PEventEdge.posedge else PEventEdge.negedge)]
  | .event events _ => events.map fun e => (e.signal, e.edge)
  | _ => []

/-- The edge-qualified events (posedge, negedge, `edge`). -/
def CoreMemProc.qualifiedEdges (p : CoreMemProc) : List (String × PEventEdge) :=
  p.eventList.filter (·.2 != .any)

/-- Reactive processes (woken by a change of what they read or of a level event):
the `Schedule:preemptive` label's notion. -/
def CoreMemProc.reactive : CoreMemProc → Bool
  | .comb _ | .latch _ | .implicit _ => true
  | .event events _ => events.any (fun e => e.edge == .any)
  | _ => false

/-- Level-sensitive processes: reactive ones and the continuous drivers
(continuous assignments, gate primitives: clause 28 re-evaluates a gate on an
input change). -/
def CoreMemProc.level (p : CoreMemProc) : Bool :=
  p.reactive || match p with
    | .assign _ _ | .primitive _ _ _ => true
    | _ => false

/-- Processes that run once at time zero after every always procedure has started
(§§9.2.2.2, 9.2.2.3). -/
def CoreMemProc.combLike : CoreMemProc → Bool
  | .comb _ | .latch _ => true
  | _ => false

/-- What can wake a process, coarsely: what it reads, plus its event signals. -/
def CoreMemProc.wakeNames (p : CoreMemProc) : List String :=
  p.readNames ++ p.eventList.map (·.1)

/-- What the level-sensitive processes that write `target` read: one step of the
combinational cone (continuous assignments, primitives, always_comb, always_latch,
`always @*`, level event lists). -/
def coreMemLevelSourcesOf (ps : List CoreMemProc) (target : String) : List String :=
  ps.flatMap fun p => if p.level && p.writeNames.contains target then p.wakeNames else []

/-- `names` closed backward through the combinational cone (bounded). -/
def coreMemConeBack (ps : List CoreMemProc) : Nat → List String → List String
  | 0, names => names
  | fuel + 1, names =>
      let expanded := (names ++ names.flatMap (coreMemLevelSourcesOf ps)).eraseDups
      if expanded == names then names else coreMemConeBack ps fuel expanded

/-- What the level-sensitive processes that read `source` write: one step forward. -/
def coreMemLevelTargetsOf (ps : List CoreMemProc) (source : String) : List String :=
  ps.flatMap fun p => if p.level && p.wakeNames.contains source then p.writeNames else []

/-- `names` closed forward through the combinational cone (bounded). -/
def coreMemConeFwd (ps : List CoreMemProc) : Nat → List String → List String
  | 0, names => names
  | fuel + 1, names =>
      let expanded := (names ++ names.flatMap (coreMemLevelTargetsOf ps)).eraseDups
      if expanded == names then names else coreMemConeFwd ps fuel expanded


/-- The top-level inputs and the child ports connected to them, through any number
of hierarchy levels: a port connection `assign u.c = c` whose source is an input
or such a port.  None of them changes at time zero (an input stays x until the
environment drives it). -/
def coreMemInputAliases (d : PDesign) (ps : List CoreMemProc) : Nat → List String → List String
  | 0, names => names
  | fuel + 1, names =>
      let step := ps.filterMap fun p => match p with
        | .assign (.ident target) (.ident source) =>
            if (coreMemInputPortB d source || names.contains source) &&
                !names.contains target then some target else none
        | _ => none
      if step.isEmpty then names else coreMemInputAliases d ps fuel (names ++ step.eraseDups)

/-- A continuous assignment that only copies an input (or a name that copies one: a
port connection, an alias) is not a time-zero write: the input is still x at time zero,
so the copy does not change. -/
def coreMemProcPortAlias (d : PDesign) (aliases : List String) : CoreMemProc → Bool
  | .assign (.ident _) (.ident source) => coreMemInputPortB d source || aliases.contains source
  | _ => false

/-- The names a process writes at time zero in an order that is OPEN against an
always procedure reaching its event control (§§4.7, 9.4.2, 10.3): initial
procedures, continuous assignments and gate primitives (port aliases excluded).
always_comb and always_latch are not here: they run after every always procedure
has started, so their updates wake the waiting controls (`timeZeroEvents`). -/
def coreMemOpenTimeZeroWrites (d : PDesign) (aliases : List String) (p : CoreMemProc) :
    List String :=
  if coreMemProcPortAlias d aliases p then [] else
  match p with
  | .initial _ | .assign _ _ | .primitive _ _ _ => p.writeNames
  | _ => []

/-! ### Schedule obligations: one definition (issue 13, rounds 5 and 6)

Over the executor's own process list (`CoreMemDesign.processes`) each process has read
locations, Active-region and NBA write locations (per bit, element or field where the
select is constant, else the whole object) and a trigger.  For each time step of the
stimulus contract -- time zero, the data action, each edge input alone -- the rounds of
the step are computed to their fixpoint: round 0 is the Active region the step opens,
round k + 1 the Active region the NBA updates of round k open (IEEE 1800-2023 §§4.4-4.6).
Every two processes that can be pending in one round, one writing a location the other
reads or writes (or what its trigger reads, where the trigger can fire with it pending),
and every NBA writer against the readers of the next round, is an obligation, unless an
exemption applies:

* E1, orders the standard fixes and canonical E's step implements: an Active-region read
  before the NBA update of its own step (§§4.4, 4.5) where the reader is woken by the
  step's action or by a continuous/combinational update of it -- not where it is woken
  (through any cone) by a blocking write of a clocked process, which the step runs after
  the NBA commit (that family keeps `Schedule:region-order`); and always_comb /
  always_latch running at time zero after every procedure started (§§9.2.2.2, 9.2.2.3).
* E2, stateless acyclic cones, statefulness COMPUTED: a continuous assignment, a gate
  primitive, or an always_comb / always @* that assigns every root it writes on every path
  (no inferred storage), not on a combinational cycle, whose output no process with memory
  in the same round reads.
* E3, never in one round of a step.

Every approximation adds pairs (the table is in the issue-13 report): reads of procedural
bodies are whole objects; triggers ignore polarity; cones are per root; a step whose rounds
do not reach a fixpoint within the cap gets every pair among the processes that ran
(`Schedule:order-open`, and the status says the cap was hit).  An empty list is not proof
of race-freedom: the exemptions are argued, not theorems. -/

/-- A location's root (before the first select). -/
def coreMemLocRoot (l : String) : String :=
  (l.splitOn "[").headD l |>.splitOn "." |>.headD l

/-- Walk two locations' characters together: they overlap when one ends where the other
starts a select (a path prefix), or when they part where both start a select of different
kinds (an index against a field: pessimistically overlapping).  Parting anywhere else is a
different name, index or field. -/
def coreMemLocOverlapChars : List Char → List Char → Bool
  | [], [] => true
  | [], c :: _ | c :: _, [] => c == '[' || c == '.'
  | c :: xs, d :: ys =>
      if c == d then coreMemLocOverlapChars xs ys
      else (c == '[' || c == '.') && (d == '[' || d == '.')

/-- Two locations overlap: one is the other or a path prefix of it (the root included), or
after a common path prefix their selects are of different kinds (pessimistic: a field
against an index may share bits).  Round 6 extends the different-kinds rule from the first
select to every depth. -/
def coreMemLocOverlap (a b : String) : Bool :=
  coreMemLocOverlapChars a.toList b.toList

def coreMemLocsMeet (xs ys : List String) : Bool := xs.any fun x => ys.any (coreMemLocOverlap x)

/-- The bits of a constant part select (at most 64; wider ones are the whole object). -/
def coreMemPartLocs (n : String) (a b : Int) : List String :=
  let lo := min a b
  let hi := max a b
  if hi - lo < 64 && lo ≥ 0 then
    (List.range (hi - lo + 1).toNat).map fun (k : Nat) => s!"{n}[{lo + (k : Int)}]"
  else [n]

/-- A constant index: an INT-class expression (`PExpr.isInt`) that the loader's own constant
evaluator decides (`evalIntTarget`, 32-bit signed as an index is); anything else is not
constant, and its select is then the whole object or the constant prefix of its path. -/
def coreMemConstIdx (env : IEnv) (e : PExpr) : Option Int :=
  if e.isInt env then (evalIntTarget env e).toOption else none

/-- A select path's location: the name with each index while they are constant (the
constant prefix: a write through a non-constant index covers everything under it). -/
def coreMemIdxPath (ci : PExpr → Option Int) (n : String) : List PExpr → String × Bool
  | [] => (n, true)
  | i :: rest => match ci i with
    | some k => coreMemIdxPath ci s!"{n}[{k}]" rest
    | none => (n, false)

/-- The bits of a part select over location `pre` (`[a:b]`, `[a +: w]`, `[a -: w]`). -/
def coreMemPartModeLocs (ci : PExpr → Option Int) (pre : String) (mode : PartMode)
    (a b : PExpr) : List String :=
  match mode, ci a, ci b with
  | .range, some x, some y => coreMemPartLocs pre x y
  | .up, some x, some w => if w ≥ 1 then coreMemPartLocs pre x (x + w - 1) else [pre]
  | .down, some x, some w => if w ≥ 1 then coreMemPartLocs pre (x - w + 1) x else [pre]
  | _, _, _ => [pre]

/-- The locations a target writes (per bit, element or field where the select is constant;
else the constant prefix of the path, or the whole object). -/
def coreMemLhsLocs (ci : PExpr → Option Int) : PLhs → List String
  | .ident n => [n]
  | .bitSel n i => match ci i with
    | some k => [s!"{n}[{k}]"]
    | none => [n]
  | .partSel n a b => coreMemPartModeLocs ci n .range a b
  | .arrayElem n idx => [(coreMemIdxPath ci n idx).1]
  | .arrayBitSel n idx bit =>
      let (pre, full) := coreMemIdxPath ci n idx
      if full then (match ci bit with | some k => [s!"{pre}[{k}]"] | none => [pre]) else [pre]
  | .arrayPart n idx mode a b =>
      let (pre, full) := coreMemIdxPath ci n idx
      if full then coreMemPartModeLocs ci pre mode a b else [pre]
  | .aggregateMember n path =>
      [(path.foldl (fun (acc : String × Bool) st =>
        if !acc.2 then acc else
        match st with
        | (some f, none) => (acc.1 ++ "." ++ f, true)
        | (none, some e) => (match ci e with
          | some k => (acc.1 ++ s!"[{k}]", true)
          | none => (acc.1, false))
        | _ => (acc.1, false)) (n, true)).1]
  | .concat parts => parts.attach.flatMap fun ⟨p, _⟩ => coreMemLhsLocs ci p
termination_by e => sizeOf e

mutual
/-- Write locations of a statement with their kind (`true` = blocking, Active region). -/
def coreMemStmtWriteLocs (ci : PExpr → Option Int) : PStmt → List (String × Bool)
  | .blockingAssign n _ | .localDecl n _ _ => [(n, true)]
  | .nbaAssign n _ => [(n, false)]
  | .blockingAssignL t _ => (coreMemLhsLocs ci t).map (·, true)
  | .nbaAssignL t _ => (coreMemLhsLocs ci t).map (·, false)
  | .ifStmt _ t none => coreMemStmtWriteLocs ci t
  | .ifStmt _ t (some e) => coreMemStmtWriteLocs ci t ++ coreMemStmtWriteLocs ci e
  | .block body => coreMemStmtWriteLocsList ci body
  | .forLoop _ _ _ _ body => coreMemStmtWriteLocs ci body
  | .caseStmt _ items none _ _ => coreMemCaseWriteLocs ci items
  | .caseStmt _ items (some dflt) _ _ => coreMemCaseWriteLocs ci items ++ coreMemStmtWriteLocs ci dflt
  | _ => []

def coreMemStmtWriteLocsList (ci : PExpr → Option Int) : List PStmt → List (String × Bool)
  | [] => []
  | s :: rest => coreMemStmtWriteLocs ci s ++ coreMemStmtWriteLocsList ci rest

def coreMemCaseWriteLocs (ci : PExpr → Option Int) : List (List PExpr × PStmt) → List (String × Bool)
  | [] => []
  | item :: rest => coreMemStmtWriteLocs ci item.2 ++ coreMemCaseWriteLocs ci rest
end

mutual
/-- Roots a statement assigns WHOLE on every path (no inferred storage), for E2. -/
def coreMemStmtAssignsAll : PStmt → List String
  | .blockingAssign n _ | .localDecl n _ _ => [n]
  | .blockingAssignL (.ident n) _ => [n]
  | .ifStmt _ t (some e) =>
      let a := coreMemStmtAssignsAll t
      let b := coreMemStmtAssignsAll e
      a.filter b.contains
  | .block body => coreMemStmtAssignsAllList body
  | .caseStmt _ items (some dflt) _ _ =>
      let d := coreMemStmtAssignsAll dflt
      d.filter fun n => coreMemCaseAssignsAll items n
  | _ => []

def coreMemStmtAssignsAllList : List PStmt → List String
  | [] => []
  | s :: rest => coreMemStmtAssignsAll s ++ coreMemStmtAssignsAllList rest

def coreMemCaseAssignsAll : List (List PExpr × PStmt) → String → Bool
  | [], _ => true
  | item :: rest, n => (coreMemStmtAssignsAll item.2).contains n && coreMemCaseAssignsAll rest n
end

/-- The location an expression denotes when it is a variable or a constant select path. -/
def coreMemExprLoc? (ci : PExpr → Option Int) : PExpr → Option String
  | .ident n => some n
  | .bitSel b i => match coreMemExprLoc? ci b, ci i with
    | some l, some k => some s!"{l}[{k}]"
    | _, _ => none
  | .arrayElem n idx =>
      let (pre, full) := coreMemIdxPath ci n idx
      if full then some pre else none
  | _ => none

mutual
/-- Read locations of a continuous driver's expression: constant selects per bit, element
or row; a select with a non-constant index reads the constant prefix of its path (and the
index's signals); every other construct its whole signals (`coreMemSignalNames`). -/
def coreMemExprLocs (ci : PExpr → Option Int) : PExpr → List String
  | .bitSel b i => match coreMemExprLoc? ci b with
    | some l => (match ci i with
      | some k => [s!"{l}[{k}]"]
      | none => l :: coreMemExprLocs ci i)
    | none => coreMemSignalNames (.bitSel b i)
  | .partSel b x y => match coreMemExprLoc? ci b with
    | some l => coreMemPartModeLocs ci l .range x y ++ coreMemSignalNames x ++ coreMemSignalNames y
    | none => coreMemSignalNames (.partSel b x y)
  | .arrayElem n idx =>
      (coreMemIdxPath ci n idx).1 :: coreMemExprLocsList ci idx
  | .arrayPart n idx mode a b =>
      let (pre, full) := coreMemIdxPath ci n idx
      (if full then coreMemPartModeLocs ci pre mode a b else [pre]) ++
        coreMemExprLocsList ci idx ++ coreMemSignalNames a ++ coreMemSignalNames b
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a | .reduce _ a =>
      coreMemExprLocs ci a
  | .binary _ a b => coreMemExprLocs ci a ++ coreMemExprLocs ci b
  | .ternary c a b => coreMemExprLocs ci c ++ coreMemExprLocs ci a ++ coreMemExprLocs ci b
  | .concat ps => coreMemExprLocsList ci ps
  | e => coreMemSignalNames e

def coreMemExprLocsList (ci : PExpr → Option Int) : List PExpr → List String
  | [] => []
  | e :: rest => coreMemExprLocs ci e ++ coreMemExprLocsList ci rest
end

/-- Read locations (procedural bodies: whole objects). -/
def CoreMemProc.readLocs (ci : PExpr → Option Int) (p : CoreMemProc) : List String :=
  match p with
  | .assign target value => coreMemLhsReadNames target ++ coreMemExprLocs ci value
  | .primitive _ target inputs => coreMemLhsReadNames target ++ coreMemExprLocsList ci inputs
  | _ => p.readNames

def CoreMemProc.writeLocs (ci : PExpr → Option Int) (p : CoreMemProc) : List (String × Bool) :=
  match p with
  | .assign target _ | .primitive _ target _ => (coreMemLhsLocs ci target).map (·, true)
  | .edge q => coreMemStmtWriteLocs ci q.body
  | .initial b | .comb b | .implicit b | .latch b | .event _ b => coreMemStmtWriteLocs ci b
  | .unsupported _ _ => []

/-- Active-region write locations (blocking, continuous). -/
def CoreMemProc.activeLocs (ci : PExpr → Option Int) (p : CoreMemProc) : List String :=
  ((p.writeLocs ci |>.filter (·.2)).map (·.1)).eraseDups

/-- NBA write locations, per location (a root written both ways keeps both kinds). -/
def CoreMemProc.nbaLocs (ci : PExpr → Option Int) (p : CoreMemProc) : List String :=
  ((p.writeLocs ci |>.filter (!·.2)).map (·.1)).eraseDups

/-- Trigger locations: event controls (whole signals), or a level process's reads. -/
def CoreMemProc.triggerLocs (ci : PExpr → Option Int) (p : CoreMemProc) : List String :=
  match p with
  | .edge _ | .event _ _ => p.eventList.map (·.1)
  | .comb _ | .latch _ | .implicit _ | .assign _ _ | .primitive _ _ _ => p.readLocs ci
  | _ => []

/-- E2's stateless processes, computed: a continuous driver, or an always_comb / always @*
that assigns every root it writes on every path.  (System functions admitted by the
loader -- $clog2, $bits, $high, $size, $test$plusargs -- are pure; user functions are not
admitted.) -/
def CoreMemProc.stateless (p : CoreMemProc) : Bool :=
  match p with
  | .assign _ _ | .primitive _ _ _ => true
  | .comb b | .implicit b =>
      let all := coreMemStmtAssignsAll b
      (p.writeNames.eraseDups).all all.contains
  | _ => false

def CoreMemProc.clocked : CoreMemProc → Bool
  | .edge _ | .event _ _ => true
  | _ => false

def CoreMemProc.describe (p : CoreMemProc) : String :=
  let kind := match p with
    | .edge _ => "edge" | .event _ _ => "event" | .assign _ _ => "assign"
    | .primitive op _ _ => s!"primitive {op}" | .initial _ => "initial" | .comb _ => "always_comb"
    | .implicit _ => "always @*" | .latch _ => "always_latch" | .unsupported k _ => k
  let ev := p.eventList.map (fun (s, e) => match e with
    | .posedge => s!"posedge {s}" | .negedge => s!"negedge {s}" | .both => s!"edge {s}" | .any => s)
  let w := (p.writeNames.eraseDups.take 4)
  s!"{kind}{if ev.isEmpty then "" else " @(" ++ ", ".intercalate ev ++ ")"} writes {w}"

structure CoreMemStepAction where
  name : String
  changes : List String
  timeZero : Bool := false

/-- The steps of the stimulus contract (decision 2026-12-01). -/
def coreMemStepActions (d : PDesign) (ps : List CoreMemProc) : List CoreMemStepAction :=
  let inputs := (d.decls.filter (·.isInput)).map (·.name)
  let edgeIns := (ps.flatMap fun p => p.qualifiedEdges.map (·.1)).eraseDups.filter inputs.contains
  let dataIns := inputs.filter fun n => !edgeIns.contains n
  { name := "data", changes := dataIns } ::
    (edgeIns.map fun e => { name := s!"edge input {e}", changes := [e] }) ++
      [{ name := "time zero", changes := [], timeZero := true }]

/-! ### Reads through user functions and member-path indices (round 6)

`coreMemSignalNames` lists a member path's base, not the signals of its runtime index steps;
those are added here.  An automatic function's body may read module variables (the executor evaluates it against
the design's state, `CoreMemDesign.evalRuntimeFnExpr`; it may write only its locals).  So a
process that calls a function reads every name of the design's state the function's body
reads (not its formals, locals or result variable), and those of the functions it calls,
transitively (whole objects). -/

def coreMemCallsOf (ds : List ConstDep) : List String :=
  ds.filterMap fun d => match d with
    | .call n => some n
    | _ => none

mutual
/-- Every expression of a statement, target index expressions included. -/
def coreMemStmtExprs : PStmt → List PExpr
  | .blockingAssign _ v | .nbaAssign _ v => [v]
  | .blockingAssignL t v | .nbaAssignL t v => v :: coreMemLhsExprs t
  | .localDecl _ _ init | .automaticDecl _ _ init => init.toList
  | .ifStmt c t el =>
      c :: coreMemStmtExprs t ++
        (match el with
         | some s => coreMemStmtExprs s
         | none => [])
  | .block body => coreMemStmtExprsList body
  | .forLoop _ i c s body => i :: c :: s :: coreMemStmtExprs body
  | .caseStmt subj items dflt _ _ =>
      subj :: coreMemCaseExprs items ++
        (match dflt with
         | some s => coreMemStmtExprs s
         | none => [])
  | .unsupported .. => []

def coreMemStmtExprsList : List PStmt → List PExpr
  | [] => []
  | s :: rest => coreMemStmtExprs s ++ coreMemStmtExprsList rest

def coreMemCaseExprs : List (List PExpr × PStmt) → List PExpr
  | [] => []
  | (es, s) :: rest => es ++ coreMemStmtExprs s ++ coreMemCaseExprs rest

def coreMemLhsExprs : PLhs → List PExpr
  | .ident _ => []
  | .bitSel _ i => [i]
  | .partSel _ a b => [a, b]
  | .concat parts => coreMemLhsExprsList parts
  | .arrayElem _ idx => idx
  | .arrayBitSel _ idx bit => bit :: idx
  | .arrayPart _ idx _ a b => a :: b :: idx
  | .aggregateMember _ path => path.filterMap (·.2)

def coreMemLhsExprsList : List PLhs → List PExpr
  | [] => []
  | t :: rest => coreMemLhsExprs t ++ coreMemLhsExprsList rest
end

/-- Every expression of a process. -/
def CoreMemProc.exprs : CoreMemProc → List PExpr
  | .edge q => coreMemStmtExprs q.body
  | .initial b | .comb b | .implicit b | .latch b | .event _ b => coreMemStmtExprs b
  | .assign t v => v :: coreMemLhsExprs t
  | .primitive _ t ins => ins ++ coreMemLhsExprs t
  | .unsupported _ _ => []

mutual
/-- Signals read by the runtime index steps of aggregate member paths inside an expression
(`coreMemSignalNames` lists a member path's base only). -/
def coreMemPathIdxNames : PExpr → List String
  | .aggregateMember _ path => coreMemPathIdxNamesPath path
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => coreMemPathIdxNames a
  | .binary _ a b | .bitSel a b | .repl a b => coreMemPathIdxNames a ++ coreMemPathIdxNames b
  | .partSel a b c | .ternary a b c =>
      coreMemPathIdxNames a ++ coreMemPathIdxNames b ++ coreMemPathIdxNames c
  | .concat xs | .functionCall _ xs | .arrayElem _ xs => coreMemPathIdxNamesList xs
  | .arrayPart _ xs _ a b =>
      coreMemPathIdxNamesList xs ++ coreMemPathIdxNames a ++ coreMemPathIdxNames b
  | .packageAggElem _ _ i => coreMemPathIdxNames i
  | _ => []

def coreMemPathIdxNamesList : List PExpr → List String
  | [] => []
  | e :: rest => coreMemPathIdxNames e ++ coreMemPathIdxNamesList rest

def coreMemPathIdxNamesPath : List (Option String × Option PExpr) → List String
  | [] => []
  | (_, none) :: rest => coreMemPathIdxNamesPath rest
  | (_, some e) :: rest =>
      coreMemSignalNames e ++ coreMemPathIdxNames e ++ coreMemPathIdxNamesPath rest
end

mutual
/-- The names a function-body statement reads (locals included). -/
def coreMemFnStmtNames : PFnStmt → List String
  | .decl _ _ _ _ init _ =>
      match init with
      | some e => coreMemSignalNames e
      | none => []
  | .assign t v => coreMemLhsReadNames t ++ coreMemSignalNames v
  | .incDec n _ => [n]
  | .ifStmt c t el =>
      coreMemSignalNames c ++ coreMemFnStmtNames t ++
        (match el with
         | some s => coreMemFnStmtNames s
         | none => [])
  | .caseStmt subj items dflt =>
      coreMemSignalNames subj ++ coreMemFnItemNames items ++
        (match dflt with
         | some s => coreMemFnStmtNames s
         | none => [])
  | .forLoop init c step body =>
      coreMemFnStmtNamesList init ++ coreMemSignalNames c ++ coreMemFnStmtNamesList step ++
        coreMemFnStmtNames body
  | .block ss => coreMemFnStmtNamesList ss
  | .ret (some e) => coreMemSignalNames e
  | .ret none => []
  | .breakStmt => []
  | .unsupported .. => []

def coreMemFnStmtNamesList : List PFnStmt → List String
  | [] => []
  | s :: rest => coreMemFnStmtNames s ++ coreMemFnStmtNamesList rest

def coreMemFnItemNames : List (List PExpr × PFnStmt) → List String
  | [] => []
  | (es, s) :: rest => coreMemSignalNamesList es ++ coreMemFnStmtNames s ++ coreMemFnItemNames rest
end

mutual
/-- The names a function-body statement declares (its locals, loop variables included). -/
def coreMemFnStmtDecls : PFnStmt → List String
  | .decl n _ _ _ _ => [n]
  | .ifStmt _ t el =>
      coreMemFnStmtDecls t ++
        (match el with
         | some s => coreMemFnStmtDecls s
         | none => [])
  | .caseStmt _ items dflt =>
      coreMemFnItemDecls items ++
        (match dflt with
         | some s => coreMemFnStmtDecls s
         | none => [])
  | .forLoop init _ step body =>
      coreMemFnStmtDeclsList init ++ coreMemFnStmtDeclsList step ++ coreMemFnStmtDecls body
  | .block ss => coreMemFnStmtDeclsList ss
  | .breakStmt => []
  | _ => []

def coreMemFnStmtDeclsList : List PFnStmt → List String
  | [] => []
  | s :: rest => coreMemFnStmtDecls s ++ coreMemFnStmtDeclsList rest

def coreMemFnItemDecls : List (List PExpr × PFnStmt) → List String
  | [] => []
  | (_, s) :: rest => coreMemFnStmtDecls s ++ coreMemFnItemDecls rest
end

/-- A function's own free reads (what its body reads that is not a formal, a local or its
result variable: the design's state) and the functions it calls. -/
def coreMemFnOwn (f : PFunction) : List String × List String :=
  let bound := f.name :: f.formals.map (·.name)
  match f.stmts with
  | some ss =>
      let bound := bound ++ coreMemFnStmtDeclsList ss
      ((coreMemFnStmtNamesList ss).filter (!bound.contains ·),
       coreMemCallsOf (PFnStmt.constDepsList ss))
  | none =>
      let reads := f.body.map coreMemSignalNames |>.getD []
      let calls := f.body.map (fun body => coreMemCallsOf body.constDeps) |>.getD []
      (reads.filter (!bound.contains ·), calls)

/-- The names read by the functions in `pending` and by every function they call, each
function visited once (`fuel` exceeds every entry that can be pending).  A name that is not
a declared function contributes nothing: the executor refuses such a call. -/
def coreMemFnReadsClose (fns : List PFunction) :
    Nat → List String → List String → List String → List String
  | 0, _, _, acc => acc
  | f + 1, pending, seen, acc =>
      match pending with
      | [] => acc
      | n :: rest =>
          if seen.contains n then coreMemFnReadsClose fns f rest seen acc else
          match fns.find? (·.name == n) with
          | none => coreMemFnReadsClose fns f rest (n :: seen) acc
          | some fn =>
              let (r, c) := coreMemFnOwn fn
              coreMemFnReadsClose fns f (c ++ rest) (n :: seen) (acc ++ r)

/-- What a parser-expression list reads through the functions it calls (the design's state
their bodies read, transitively). -/
def coreMemExprFnStateReads (fns : List PFunction) (es : List PExpr) : List String :=
  let c := es.flatMap fun e => coreMemCallsOf e.constDeps
  if c.isEmpty || fns.isEmpty then [] else
  let fuel := c.length + fns.length +
    fns.foldl (fun n f => n + (coreMemFnOwn f).2.length) 0 + 2
  coreMemFnReadsClose fns fuel c [] []

/-- What a process reads through the functions it calls (the design's state their bodies
read, transitively). -/
def coreMemProcFnStateReads (fns : List PFunction) (p : CoreMemProc) : List String :=
  coreMemExprFnStateReads fns p.exprs

/-- The parser-expression analogue of `coreMemProcFnReads`, used by source-shaped
declaration initializers without lowering them to an executable process. -/
def coreMemExprFnReads (fns : List PFunction) (es : List PExpr) : List String :=
  es.flatMap coreMemPathIdxNames ++ coreMemExprFnStateReads fns es

/-- What a process reads beyond `CoreMemProc.readNames`: through the functions it calls,
and in the runtime index steps of aggregate member paths it reads. -/
def coreMemProcFnReads (fns : List PFunction) (p : CoreMemProc) : List String :=
  coreMemExprFnReads fns p.exprs

/-! ### The analysis, computed with indexes (round 6, F8)

The definition is the one stated above (steps, rounds to their fixpoint, the pair rules,
E1-E3); this section computes it without the quadratic scans of round 5.  The indexes only
FIND candidates: every test is still the exact one (`coreMemLocOverlap`, name membership),
so an index changes the cost, never a pair.  The location index is used once, to build the
analysis' table of locations with their exact overlap relation (`CoreMemLocTable`); the
steps then work on location ids.

A location is filed under itself, under each of its path prefixes (the text before each
`[` or `.`), and under each proper path prefix with the kind of the select that follows.
Two locations overlap (`coreMemLocOverlap`) only when one is a path prefix of the other or
they part after a common path prefix with selects of different kinds; `lookup` returns
every entry in one of these relations to the probe, a superset of the overlapping ones.

E2's cones are over processes and locations (level-sensitive `j` to every `k` reading or
waiting on a location overlapping one `j` writes); the W4 family's are over names (an edge
from `s` to `t` when a level-sensitive process wakes on `s` and writes `t`: coarser, so it
finds the family more often, which only keeps more of master's refusals).  Both are closed
to their fixpoint (round 5 cut them at 64 layers, which could hide a cycle or an observer
and so drop a pair). -/

/-- Remove duplicates, keeping first occurrences (linear). -/
def coreMemDedup (xs : List String) : List String :=
  (xs.foldl (fun (acc : Std.HashSet String × List String) x =>
    if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) ({}, [])).2.reverse

/-- The name part of a location: the text before its first `[`. -/
def coreMemNameKey (l : String) : String := (l.splitOn "[").headD l

/-- Every dot-prefix of a name part, shortest first, the name part itself last. -/
def coreMemDotPrefixes (k : String) : List String :=
  let segs := k.splitOn "."
  (List.range segs.length).map fun n => ".".intercalate (segs.take (n + 1))

/-- One pass over a location: `(the text before a select, the select's first character)`
for each `[` or `.` after the first character, in order. -/
def coreMemPathCuts (l : String) : List (String × String) :=
  let (_, acc, _) := l.foldl (fun (st : String × List (String × String) × Bool) c =>
    let (cur, acc, first) := st
    if !first && (c == '[' || c == '.') then (cur.push c, (cur, c.toString) :: acc, false)
    else (cur.push c, acc, false)) ("", [], true)
  acc.reverse

/-- The path prefixes of a location: the text before each `[` or `.` it contains (after the
first character), and the location itself last.  `s[3][4]` has `s`, `s[3]`, `s[3][4]`. -/
def coreMemPathPrefixes (l : String) : List String :=
  (coreMemPathCuts l).map (·.1) ++ [l]

/-- A location index.  `exact` files a location under itself, `pref` under each of its path
prefixes, `kind` under each proper path prefix with the kind of the select that follows it. -/
structure CoreMemLocIx (α : Type) where
  exact : Std.HashMap String (Array α) := {}
  pref : Std.HashMap String (Array α) := {}
  kind : Std.HashMap String (Array α) := {}
deriving Inhabited

/-- `(p, the select kind after p)` for each proper path prefix `p` of `l`. -/
def coreMemSelectKinds (l : String) : List (String × String) := coreMemPathCuts l

def CoreMemLocIx.insert {α : Type} (ix : CoreMemLocIx α) (l : String) (x : α) :
    CoreMemLocIx α :=
  { exact := ix.exact.insert l ((ix.exact.getD l #[]).push x),
    pref := (coreMemPathPrefixes l).foldl (fun m p => m.insert p ((m.getD p #[]).push x)) ix.pref,
    kind := (coreMemSelectKinds l).foldl (fun m (p, k) =>
      let key := p ++ "|" ++ k
      m.insert key ((m.getD key #[]).push x)) ix.kind }

/-- Every entry filed under a location that may overlap `l`: those `l` is a path prefix of,
those filed exactly under a proper path prefix of `l`, and those that part from `l` after a
common path prefix with a select of the other kind.  By `coreMemLocOverlap`'s definition
this is a superset of the overlapping ones. -/
def CoreMemLocIx.lookup {α : Type} (ix : CoreMemLocIx α) (l : String) : Array α :=
  (coreMemSelectKinds l).foldl (fun acc (p, k) =>
    let other := if k == "[" then "." else "["
    acc ++ ix.exact.getD p #[] ++ ix.kind.getD (p ++ "|" ++ other) #[]) (ix.pref.getD l #[])

/-- File process `i` under each of `locs`. -/
def CoreMemLocIx.addProc (ix : CoreMemLocIx Nat) (locs : Array String) (i : Nat) :
    CoreMemLocIx Nat :=
  (coreMemDedup locs.toList).foldl (fun ix l => ix.insert l i) ix

/-- Sorted ascending, without duplicates. -/
def coreMemSortNats (xs : Array Nat) : Array Nat :=
  (xs.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]

abbrev CoreMemNameIx := Std.HashMap String (Array Nat)

def coreMemNameIxAdd (m : CoreMemNameIx) (names : List String) (i : Nat) : CoreMemNameIx :=
  names.foldl (fun m n => m.insert n ((m.getD n #[]).push i)) m

/-- The combinational graph over names (the relation of `coreMemConeFwd` and
`coreMemConeBack`): `levelWake` / `levelWrite` index the level-sensitive processes by the
names they wake on / write. -/
structure CoreMemNameGraph where
  wakeN : Array (List String)
  writeN : Array (List String)
  level : Array Bool
  levelWake : CoreMemNameIx
  levelWrite : CoreMemNameIx
  fuel : Nat
deriving Inhabited

def CoreMemNameGraph.ofProcs (fr : CoreMemProc → List String) (ps : Array CoreMemProc) :
    CoreMemNameGraph :=
  let wakeN := ps.map fun p => coreMemDedup (p.wakeNames ++ fr p)
  let writeN := ps.map fun p => coreMemDedup p.writeNames
  let level := ps.map (·.level)
  let (lw, lr) := (List.range ps.size).foldl (fun (acc : CoreMemNameIx × CoreMemNameIx) i =>
      if level[i]! then (coreMemNameIxAdd acc.1 wakeN[i]! i, coreMemNameIxAdd acc.2 writeN[i]! i)
      else acc) ({}, {})
  { wakeN, writeN, level, levelWake := lw, levelWrite := lr,
    fuel := wakeN.foldl (fun n xs => n + xs.length) 0 + writeN.foldl (fun n xs => n + xs.length) 0 + 2 }

/-- Breadth-first closure of `frontier` along `step`.  Every layer adds a name or the walk
stops, and the graph's `fuel` exceeds the number of names, so this is the fixpoint. -/
def coreMemNameClose (step : String → List String) : Nat → Std.HashSet String → List String →
    Std.HashSet String
  | 0, seen, _ => seen
  | f + 1, seen, frontier =>
      let (seen', new) := frontier.foldl (fun (acc : Std.HashSet String × List String) n =>
        (step n).foldl (fun (acc : Std.HashSet String × List String) t =>
          if acc.1.contains t then acc else (acc.1.insert t, t :: acc.2)) acc) (seen, [])
      if new.isEmpty then seen' else coreMemNameClose step f seen' new

/-- The forward cone of `start` (itself included). -/
def CoreMemNameGraph.fwd (g : CoreMemNameGraph) (start : List String) : Std.HashSet String :=
  coreMemNameClose (fun n => (g.levelWake.getD n #[]).toList.flatMap fun j => g.writeN[j]!)
    g.fuel (start.foldl (fun s n => s.insert n) {}) start

/-- The backward cone of `start` (itself included). -/
def CoreMemNameGraph.back (g : CoreMemNameGraph) (start : List String) : Std.HashSet String :=
  coreMemNameClose (fun n => (g.levelWrite.getD n #[]).toList.flatMap fun j => g.wakeN[j]!)
    g.fuel (start.foldl (fun s n => s.insert n) {}) start

/-- One depth-first walk with an explicit stack; `post` collects the nodes in post-order.
`none` only if `fuel` runs out (callers give more than nodes + edges, so it does not; a
`none` is treated pessimistically). -/
def coreMemDfs (adj : Array (Array Nat)) : Nat → Array Bool → List (Nat × Nat) → Array Nat →
    Option (Array Bool × Array Nat)
  | 0, _, _, _ => none
  | fuel + 1, vis, stack, post =>
      match stack with
      | [] => some (vis, post)
      | (u, k) :: rest =>
          let nb := adj[u]!
          if k < nb.size then
            let w := nb[k]!
            if vis[w]! then coreMemDfs adj fuel vis ((u, k + 1) :: rest) post
            else coreMemDfs adj fuel (vis.set! w true) ((w, 0) :: (u, k + 1) :: rest) post
          else coreMemDfs adj fuel vis rest (post.push u)

/-- Strongly connected components (Kosaraju): `comp[v]` names v's component. -/
def coreMemSccs (adj : Array (Array Nat)) : Option (Array Nat) :=
  let n := adj.size
  let fuel := n + adj.foldl (fun m a => m + a.size) 0 + 2
  let none0 := (List.replicate n false).toArray
  let pass1 := (List.range n).foldlM (fun (acc : Array Bool × Array Nat) v =>
    if acc.1[v]! then some acc else coreMemDfs adj fuel (acc.1.set! v true) [(v, 0)] acc.2)
    (none0, #[])
  match pass1 with
  | none => none
  | some (_, post) =>
      let radj := (List.range n).foldl (fun (r : Array (Array Nat)) u =>
        adj[u]!.foldl (fun r w => r.modify w (·.push u)) r) (List.replicate n #[]).toArray
      let pass2 := post.reverse.toList.foldlM
        (fun (acc : Array Bool × Array Nat × Nat) v =>
          if acc.1[v]! then some acc else
          match coreMemDfs radj fuel (acc.1.set! v true) [(v, 0)] #[] with
          | none => none
          | some (vis, members) =>
              some (vis, members.foldl (fun c u => c.set! u acc.2.2) acc.2.1, acc.2.2 + 1))
        (none0, (List.replicate n 0).toArray, 0)
      pass2.map (·.2.1)

/-- The analysis' location table: every location a process reads, waits on or writes (and
every input a step changes), by id, with the ids it overlaps (`coreMemLocOverlap`, itself
included).  The overlaps are found through a `CoreMemLocIx` and then checked one by one, so
`over` is exactly the overlap relation on the table; everything below works on ids. -/
structure CoreMemLocTable where
  locs : Array String
  ids : Std.HashMap String Nat
  over : Array (Array Nat)
deriving Inhabited

def CoreMemLocTable.build (all : List String) : CoreMemLocTable :=
  let locs := (coreMemDedup all).toArray
  let ids := (List.range locs.size).foldl
    (fun (m : Std.HashMap String Nat) i => m.insert locs[i]! i) {}
  let ix := (List.range locs.size).foldl
    (fun (ix : CoreMemLocIx Nat) i => ix.insert locs[i]! i) {}
  let over := locs.map fun l =>
    coreMemSortNats ((ix.lookup l).filter fun k => coreMemLocOverlap l locs[k]!)
  { locs, ids, over }

/-- A location's id (every location the analysis meets is in the table). -/
def CoreMemLocTable.id (t : CoreMemLocTable) (l : String) : Nat := t.ids.getD l 0

/-- Whether location `s` overlaps a member of `set`. -/
def CoreMemLocTable.meets (t : CoreMemLocTable) (set : Std.HashSet Nat) (s : Nat) : Bool :=
  t.over[s]!.any set.contains

/-- Whether locations `a` and `b` overlap. -/
def CoreMemLocTable.overlaps (t : CoreMemLocTable) (a b : Nat) : Bool :=
  t.over[a]!.contains b

/-- The processes filed (in `by`) under a location overlapping `s`, in index order. -/
def CoreMemLocTable.touching (t : CoreMemLocTable) (byLoc : Array (Array Nat)) (s : Nat) :
    Array Nat :=
  coreMemSortNats (t.over[s]!.foldl (fun acc l => acc ++ byLoc[l]!) #[])

def coreMemNatSet (xs : Array Nat) : Std.HashSet Nat :=
  xs.foldl (fun s x => s.insert x) {}

/-- One process's sets, computed once (location ids). -/
structure CoreMemPInfo where
  p : CoreMemProc
  reads : Array Nat
  trig : Array Nat
  act : Array Nat
  nba : Array Nat
  /-- one entry per write statement: (location, blocking) -/
  writes : Array (Nat × Bool)
  readSet : Std.HashSet Nat
  trigSet : Std.HashSet Nat
  writeSet : Std.HashSet Nat
  actSet : Std.HashSet Nat
  stateless : Bool
  clocked : Bool
  combLike : Bool
  reactive : Bool
  level : Bool
  isImplicit : Bool
  portAlias : Bool
deriving Inhabited

structure CoreMemAn where
  table : CoreMemLocTable
  info : Array CoreMemPInfo
  /-- the name graph (for the W4 family) -/
  graph : CoreMemNameGraph
  /-- processes by location: waiting on it / reading or waiting on it / writing it in the
  Active region / by NBA / any of these -/
  trigBy : Array (Array Nat)
  wakeBy : Array (Array Nat)
  actBy : Array (Array Nat)
  nbaBy : Array (Array Nat)
  anyBy : Array (Array Nat)
  /-- combinational successors: `j → k` when level-sensitive `j` writes a location
  overlapping one `k` reads or waits on -/
  succ : Array (Array Nat)
  /-- the reverse of `succ` -/
  pred : Array (Array Nat)
  e2static : Array Bool

/-- E2's static premise per process: stateless, level-sensitive and on no combinational
cycle -- its strongly connected component among the level-sensitive processes is itself
alone and it does not read what it writes (round 5's name cone test, now over locations
and to the fixpoint). -/
def coreMemE2Static (info : Array CoreMemPInfo) (succ : Array (Array Nat)) : Array Bool :=
  let lvl := info.map (·.level)
  let adj := (List.range info.size).toArray.map fun j =>
    if lvl[j]! then succ[j]!.filter (lvl[·]!) else #[]
  match coreMemSccs adj with
  | none => info.map fun _ => false
  | some comp =>
      let size := comp.foldl (fun (m : Std.HashMap Nat Nat) c => m.insert c (m.getD c 0 + 1)) {}
      (List.range info.size).toArray.map fun j =>
        info[j]!.stateless && lvl[j]! && size.getD comp[j]! 0 == 1 && !(adj[j]!.contains j)

def coreMemAnalyse (ci : PExpr → Option Int) (fr : CoreMemProc → List String) (d : PDesign)
    (aliases : List String) (ps : List CoreMemProc) (extra : List String) : CoreMemAn :=
  let arr := ps.toArray
  let raw := arr.map fun p =>
    let f := fr p
    (coreMemDedup (p.readLocs ci ++ f),
     coreMemDedup (p.triggerLocs ci ++ (if p.level then f else [])), p.writeLocs ci)
  let t := CoreMemLocTable.build
    (raw.toList.flatMap (fun (r, g, w) => r ++ g ++ w.map (·.1)) ++ extra)
  let toIds := fun (ls : List String) => (ls.map t.id).toArray
  let info := (List.range arr.size).toArray.map fun i =>
    let p := arr[i]!
    let (r, g, w) := raw[i]!
    let act := toIds (coreMemDedup ((w.filter (·.2)).map (·.1)))
    let nba := toIds (coreMemDedup ((w.filter (!·.2)).map (·.1)))
    let reads := toIds r
    let trig := toIds g
    ({ p, reads, trig, act, nba, writes := (w.map fun (l, b) => (t.id l, b)).toArray,
       readSet := coreMemNatSet reads, trigSet := coreMemNatSet trig,
       writeSet := coreMemNatSet (act ++ nba), actSet := coreMemNatSet act,
       stateless := p.stateless, clocked := p.clocked, combLike := p.combLike,
       reactive := p.reactive, level := p.level,
       isImplicit := (match p with | .implicit _ => true | _ => false),
       portAlias := coreMemProcPortAlias d aliases p } : CoreMemPInfo)
  let empty := (List.replicate t.locs.size (#[] : Array Nat)).toArray
  let add := fun (m : Array (Array Nat)) (xs : Array Nat) (i : Nat) =>
    xs.foldl (fun m x => m.modify x (·.push i)) m
  let trigBy := (List.range info.size).foldl (fun m i => add m info[i]!.trig i) empty
  let wakeBy := (List.range info.size).foldl (fun m i =>
    add m (coreMemSortNats (info[i]!.reads ++ info[i]!.trig)) i) empty
  let actBy := (List.range info.size).foldl (fun m i => add m info[i]!.act i) empty
  let nbaBy := (List.range info.size).foldl (fun m i => add m info[i]!.nba i) empty
  let anyBy := (List.range info.size).foldl (fun m i =>
    add m (coreMemSortNats (info[i]!.reads ++ info[i]!.trig ++ info[i]!.act ++ info[i]!.nba)) i)
    empty
  let succ := (List.range info.size).toArray.map fun j =>
    let x := info[j]!
    if !x.level then #[] else
    coreMemSortNats ((x.act ++ x.nba).foldl (fun acc w => acc ++ t.touching wakeBy w) #[])
  let pred := (List.range info.size).foldl (fun (r : Array (Array Nat)) j =>
    succ[j]!.foldl (fun r k => r.modify k (·.push j)) r) (info.map fun _ => #[])
  { table := t, info, graph := CoreMemNameGraph.ofProcs fr arr, trigBy, wakeBy, actBy, nbaBy,
    anyBy, succ, pred, e2static := coreMemE2Static info succ }

structure CoreMemRound where
  run : Array Bool
  changed : Std.HashSet Nat
  nba : List Nat
deriving Inhabited

/-- Close a round to its fixpoint with a worklist: a changed location wakes every process
waiting on an overlapping location; a woken process's Active writes are new changes.  Each
location enters the queue once, so `fuel` (more than every location that can enter) is
never exhausted; `none` if it were (the caller then takes the cap: no pair dropped). -/
def coreMemRoundCloseW (an : CoreMemAn) : Nat → Array Bool → Std.HashSet Nat → List Nat →
    Option (Array Bool × Std.HashSet Nat)
  | 0, _, _, _ => none
  | fuel + 1, run, changed, queue =>
      match queue with
      | [] => some (run, changed)
      | l :: rest =>
          let (run', changed', q') := (an.table.touching an.trigBy l).foldl
            (fun (acc : Array Bool × Std.HashSet Nat × List Nat) j =>
              if acc.1[j]! then acc else
              let (ch', newLocs) := an.info[j]!.act.foldl
                (fun (a : Std.HashSet Nat × List Nat) w =>
                  if a.1.contains w then a else (a.1.insert w, w :: a.2)) (acc.2.1, [])
              (acc.1.set! j true, ch', newLocs ++ acc.2.2)) (run, changed, rest)
          coreMemRoundCloseW an fuel run' changed' q'

/-- The absorbing round of the cap: every process, every write. -/
def coreMemCapRound (an : CoreMemAn) : CoreMemRound :=
  { run := an.info.map fun _ => true,
    changed := coreMemNatSet (an.info.foldl (fun acc x => acc ++ x.act ++ x.nba) #[]),
    nba := an.info.toList.flatMap fun x => x.nba.toList }

/-- The rounds of a step, to the fixpoint: until the NBA set is empty or repeats an earlier
round's.  `(rounds, capHit)`; on the cap the last round holds every process. -/
def coreMemStepRoundsW (an : CoreMemAn) :
    Nat → List (List Nat) → Array Bool → List Nat → List CoreMemRound × Bool
  | 0, _, _, _ => ([coreMemCapRound an], true)
  | fuel + 1, seen, run0, changes =>
      -- processes already running (time zero) contribute their Active writes
      let ch1 := (List.range run0.size).foldl (fun ch i =>
        if run0[i]! then an.info[i]!.act.foldl (fun ch w => ch.insert w) ch else ch)
        (changes.foldl (fun (s : Std.HashSet Nat) x => s.insert x) {})
      -- every location enters the queue once: the initial changes, then Active writes
      let closeFuel := ch1.size + an.info.foldl (fun n x => n + x.act.size) 0 + 2
      match coreMemRoundCloseW an closeFuel run0 ch1 ch1.toList with
      | none => ([coreMemCapRound an], true)
      | some (run, ch) =>
          let nba := (coreMemSortNats (((List.range run.size).filter (run[·]!)).foldl
            (fun acc i => acc ++ an.info[i]!.nba) #[])).toList
          let rd : CoreMemRound := { run, changed := ch, nba }
          if nba.isEmpty || seen.contains nba then ([rd], false) else
          let (rest, cap) := coreMemStepRoundsW an fuel (nba :: seen)
            (an.info.map fun _ => false) nba
          (rd :: rest, cap)

def coreMemStepRoundsFor (an : CoreMemAn) (a : CoreMemStepAction) : List CoreMemRound × Bool :=
  let none0 := an.info.map fun _ => false
  if a.timeZero then
    let start := an.info.map fun x => match x.p with
      | .initial _ | .comb _ | .latch _ | .assign _ _ | .primitive _ _ _ => true
      | _ => false
    coreMemStepRoundsW an 256 [] start []
  else coreMemStepRoundsW an 256 [] none0 (a.changes.map an.table.id)

/-- Reverse breadth-first walk through level-sensitive predecessors (to the fixpoint: every
layer marks a process or the walk stops, and `fuel` exceeds the number of processes). -/
def coreMemReachBack (an : CoreMemAn) : Nat → Array Bool → List Nat → Array Bool
  | 0, vis, _ => vis
  | f + 1, vis, frontier =>
      let (vis', new) := frontier.foldl (fun (acc : Array Bool × List Nat) u =>
        an.pred[u]!.foldl (fun (acc : Array Bool × List Nat) v =>
          if acc.1[v]! || !an.info[v]!.level then acc else (acc.1.set! v true, v :: acc.2))
          acc) (vis, [])
      if new.isEmpty then vis' else coreMemReachBack an f vis' new

/-- The processes in round `rd` whose writes a process with memory in the round may observe
through level-sensitive processes (E2's third premise): they reach, along `succ`, a
stateful process that runs in the round. -/
def coreMemObserved (an : CoreMemAn) (rd : CoreMemRound) : Array Bool :=
  let start := (List.range an.info.size).filter fun k => rd.run[k]! && !an.info[k]!.stateless
  coreMemReachBack an (an.info.size + 1) (an.info.map fun _ => false) start

def coreMemE2At (an : CoreMemAn) (obs : Array Bool) (j : Nat) : Bool :=
  an.e2static[j]! && !obs[j]!

def coreMemPairLabelI (t : CoreMemLocTable) (p q : CoreMemPInfo) (s : Nat) (region : String)
    (timeZero : Bool) : String :=
  if region == "region-order" then "Schedule:region-order"
  else if region == "cap" then "Schedule:order-open"
  else if timeZero && q.clocked && t.meets q.trigSet s then "Event:time-zero"
  else if timeZero && q.isImplicit then "Schedule:implicit-start"
  else if timeZero then "Schedule:time-zero-order"
  else if (p.writes.filter fun w => w.2 && t.overlaps s w.1).size ≥ 2 then
    (if p.reactive then "Schedule:preemptive" else "Schedule:suspension")
  else if t.meets p.actSet s && t.meets q.writeSet s then "Schedule:multiple-write"
  else if p.clocked && q.clocked then "Schedule:edge-edge"
  else if p.clocked || q.clocked then "Schedule:edge-level"
  else "Schedule:level-level"

structure CoreMemPair where
  first : Nat
  second : Nat
  signal : String
  region : String
  step : String
  label : String
deriving Inhabited, BEq

/-- The pairs of one step (and whether its rounds hit the cap). -/
def coreMemStepPairsW (an : CoreMemAn) (a : CoreMemStepAction) : List CoreMemPair × Bool :=
  let t := an.table
  let (rounds, capHit) := coreMemStepRoundsFor an a
  let rs := rounds.toArray
  let pairs := (List.range rs.size).flatMap fun k =>
    let rd := rs[k]!
    let next := rs[k + 1]?
    let changedMeets := fun (x : Nat) => t.meets rd.changed x
    let obs := Thunk.mk fun _ => coreMemObserved an rd
    let obsNext := Thunk.mk fun _ => match next with
      | some nr => coreMemObserved an nr
      | none => an.info.map fun _ => false
    ((List.range rd.run.size).filter (rd.run[·]!)).flatMap fun i =>
      let p := an.info[i]!
      let twoTrig := !p.clocked && (p.trig.filter changedMeets).size ≥ 2
      let active := p.act.toList.flatMap fun s =>
        let twiceP := (p.writes.filter fun w => w.2 && t.overlaps s w.1).size ≥ 2
        let writersS := (t.touching an.actBy s).filter fun r => r != i && rd.run[r]!
        (t.touching an.anyBy s).toList.filterMap fun j =>
          if i == j || !rd.run[j]! then none else
          let q := an.info[j]!
          let readC := t.meets q.readSet s
          let writeC := t.meets q.writeSet s
          let trig := t.meets q.trigSet s
          let twice := twiceP || twoTrig || writersS.any (· != j)
          let other := q.trig.any fun x => !t.overlaps s x && changedMeets x
          -- Time zero: whether q already waits is open against every time-zero writer
          -- but always_comb / always_latch (E1, §§9.2.2.2, 9.2.2.3); port copies of an
          -- input do not change at time zero.
          let tzWait := a.timeZero && q.clocked && trig && !p.combLike && !p.portAlias
          let tzStart := a.timeZero && trig && !p.combLike && q.isImplicit && !p.portAlias
          if (readC && !coreMemE2At an obs.get j) || writeC ||
              (trig && !readC && !q.stateless && (twice || other)) || tzWait || tzStart then
            some { first := i, second := j, signal := t.locs[s]!, region := "Active",
                   step := a.name, label := coreMemPairLabelI t p q s "Active" a.timeZero }
          else none
      let nbaNext := match next with
        | none => []
        | some nr => p.nba.toList.flatMap fun s =>
            let nextMeets := fun (x : Nat) => t.meets nr.changed x
            (t.touching an.anyBy s).toList.filterMap fun j =>
              if i == j || !nr.run[j]! then none else
              let q := an.info[j]!
              let twoTriggers := q.clocked && t.meets q.trigSet s &&
                q.trig.any (fun x => !t.overlaps s x && nextMeets x)
              let wokenOnlyByS := q.trig.all fun x => t.overlaps s x || !nextMeets x
              if (t.meets q.readSet s && !wokenOnlyByS && !coreMemE2At an obsNext.get j) ||
                  t.meets q.writeSet s || twoTriggers then
                some { first := i, second := j, signal := t.locs[s]!, region := "NBA",
                       step := a.name, label := coreMemPairLabelI t p q s "NBA" false }
              else none
      let nbaSame := p.nba.toList.flatMap fun s =>
        (t.touching an.nbaBy s).toList.filterMap fun j =>
          if i < j && rd.run[j]! then
            some { first := i, second := j, signal := t.locs[s]!, region := "NBA", step := a.name,
                   label := "Schedule:multiple-write" }
          else none
      active ++ nbaNext ++ nbaSame
  -- The cap: every pair among the processes of the absorbing round (all of them) where one
  -- writes what the other reads, waits on or writes.
  let capPairs := if !capHit then [] else
    (List.range an.info.size).flatMap fun i =>
      let p := an.info[i]!
      ((p.act ++ p.nba).toList.flatMap fun s => (t.touching an.anyBy s).toList.filterMap fun j =>
        if i != j then some (min i j, max i j) else none)
      |>.map fun (x, y) =>
        { first := x, second := y, signal := "*", region := "cap", step := a.name,
          label := "Schedule:order-open" }
  (pairs ++ capPairs, capHit)

/-! A level-sensitive writer and an edge-sensitive reader need not be pending in
one of the same Active rounds for their order to matter.  The writer may settle
in the preceding input step and the edge process may sample that value in the
following edge step; IEEE 1800-2023 §§4.4-4.7 leave the relative activation
order open when both activations are enabled by the environment.  The round
walk above is intentionally local to one step, so add this computed cross-step
pair separately rather than letting E2/E3 erase it.  This is a dependency pair,
not a blanket refusal: the retained process/location sets decide both sides. -/
def coreMemCrossStepPairs (an : CoreMemAn) : List CoreMemPair :=
  (List.range an.info.size).flatMap fun i =>
    let p := an.info[i]!
    if !p.level then [] else
    (List.range an.info.size).filterMap fun j =>
      if i == j || !an.info[j]!.clocked then none else
      let q := an.info[j]!
      let hits := p.writeSet.toList.filter fun s => an.table.meets q.readSet s
      match hits.head? with
      | none => none
      | some s => some
          { first := min i j, second := max i j, signal := an.table.locs[s]!,
            region := "cross-step", step := "any", label := "Schedule:cross-step" }

/-- The W4 family (canonical E runs a process woken by a blocking write of a clocked process
after the NBA commit, IEEE 1800-2023 §§4.4, 4.5, 10.4.1 put it before): some clocked `q`
whose trigger's backward cone meets a name a clocked process writes by blocking assignment,
and whose reads' backward cone meets what a clocked process writes by NBA.  Cones to their
fixpoint; an NBA location meets the read cone when a name in the cone is a dot-prefix of
its name part or extends it (every overlap is one of these). -/
def coreMemW4PairsG (ci : PExpr → Option Int) (fr : CoreMemProc → List String)
    (ps : Array CoreMemProc) (g : CoreMemNameGraph) : List (Nat × Nat × String) :=
  let clocked := (List.range ps.size).filter fun i => ps[i]!.clocked
  let blk := coreMemDedup (clocked.flatMap fun i => ps[i]!.blockingWrites)
  if blk.isEmpty then [] else
  let nbaW := clocked.map fun i => (i, coreMemDedup (ps[i]!.nbaLocs ci))
  clocked.flatMap fun j =>
    let q := ps[j]!
    let trigCone := g.back (q.eventList.map (·.1))
    if !(blk.any trigCone.contains) then [] else
    let readCone := g.back (q.readNames ++ fr q)
    let ext := readCone.toList.foldl (fun (s : Std.HashSet String) n =>
      (coreMemDotPrefixes (coreMemNameKey n)).foldl (fun s x => s.insert x) s) {}
    nbaW.flatMap fun (i, locs) =>
      if i == j then [] else
      locs.filterMap fun l =>
        let k := coreMemNameKey l
        let hits := (coreMemDotPrefixes k).filter readCone.contains
        if !hits.isEmpty then some (i, j, hits.getLast!)
        else if ext.contains k then some (i, j, k) else none

def coreMemW4Pairs (ci : PExpr → Option Int) (fr : CoreMemProc → List String)
    (ps : List CoreMemProc) : List (Nat × Nat × String) :=
  let arr := ps.toArray
  coreMemW4PairsG ci fr arr (CoreMemNameGraph.ofProcs fr arr)

/-- Every pair of every step, without duplicates (the first occurrence kept: a pair found
in a run step keeps that step's label; time zero last), and whether a step hit the round
cap. -/
def coreMemSchedulePairsCap (ci : PExpr → Option Int) (fr : CoreMemProc → List String)
    (d : PDesign) (ps : List CoreMemProc) : List CoreMemPair × Bool :=
  let aliases := coreMemInputAliases d ps 32 []
  let acts := coreMemStepActions d ps
  let an := coreMemAnalyse ci fr d aliases ps (acts.flatMap (·.changes))
  let steps := acts.map (coreMemStepPairsW an)
  let w4 := (coreMemW4PairsG ci fr ps.toArray an.graph).map fun (i, j, s) =>
    ({ first := i, second := j, signal := s, region := "region-order", step := "any",
       label := "Schedule:region-order" } : CoreMemPair)
  -- A process the loader keeps as unsupported (canonical E refuses it when the design
  -- starts) is not read by the analyser: it is paired with every other process.
  let arr := ps.toArray
  let unread := (List.range arr.size).filter fun u =>
    match arr[u]! with | .unsupported _ _ => true | _ => false
  let unreadPairs := unread.flatMap fun u => (List.range arr.size).filterMap fun j =>
    if j == u then none else
    some ({ first := min u j, second := max u j, signal := "*", region := "unread", step := "any",
            label := "Schedule:order-open" } : CoreMemPair)
  let all := w4 ++ coreMemCrossStepPairs an ++ steps.flatMap (·.1) ++ unreadPairs
  let key := fun (x : CoreMemPair) => s!"{x.first}|{x.second}|{x.signal}|{x.region}"
  let kept := (all.foldl (fun (acc : Std.HashSet String × List CoreMemPair) x =>
    let k := key x
    if acc.1.contains k then acc else (acc.1.insert k, x :: acc.2)) ({}, [])).2.reverse
  (kept, steps.any (·.2))

def coreMemSchedulePairs (ci : PExpr → Option Int) (fr : CoreMemProc → List String)
    (d : PDesign) (ps : List CoreMemProc) : List CoreMemPair :=
  (coreMemSchedulePairsCap ci fr d ps).1

/-! ### Declaration-initializer actors (issue 13 follow-on)

Module declaration initializers are source-shaped `PDecl.init` nodes and execute in
declaration order before any `initial` or `always` procedure (§6.8).  They are not lowered
to `CoreMemProc`; this small analysis-only predicate gives each retained initializer its
own actor and compares its exact operand locations with continuous actors that can be
active in the time-zero region.  IEEE 1800-2023 §6.8 fixes the initializer-before-
procedure order, so no obligation is emitted against `initial`, `always_comb`, plain
`always @*`, event-controlled `always`, or other procedural actors.  Section §6.8 does
not fix the relative order against continuous assignments, primitive drivers, or port
drivers; simulators may therefore expose different values before the first settling
delta.  The predicate is deliberately pessimistic for those actors: a location overlap
adds a named `Schedule:declaration-initializer` obligation, while the obligation remains
dischargeable when no actor can observe the variable or net before the time-zero active
region has settled. -/

def coreMemFirstLocMeeting : List String → List String → Option String
  | [], _ => none
  | x :: xs, ys =>
      if ys.any (coreMemLocOverlap x) then some x else coreMemFirstLocMeeting xs ys

/- Continuous assignments and primitive net drivers remain separate from the
   procedural actors whose startup is ordered after declaration initialization. -/
def coreMemDeclInitProcess : CoreMemProc → Bool
  | .assign _ _ | .primitive _ _ _ => true
  | _ => false

def coreMemDeclInitProcHit (ci : PExpr → Option Int) (fns : List PFunction)
    (p : CoreMemProc) (name : String) (expr : PExpr) : Option String :=
  let initReads := coreMemDedup (coreMemExprLocs ci expr ++ coreMemExprFnReads fns [expr])
  let initWrites := [name]
  let procReads := coreMemDedup (p.readLocs ci ++ coreMemProcFnReads fns p)
  let procWrites := coreMemDedup ((p.writeLocs ci).map (·.1))
  let procTriggers := coreMemDedup
    (p.triggerLocs ci ++ (if p.level then coreMemProcFnReads fns p else []))
  match coreMemFirstLocMeeting initWrites procReads with
  | some l => some l
  | none =>
      match coreMemFirstLocMeeting initWrites procWrites with
      | some l => some l
      | none =>
          match coreMemFirstLocMeeting initReads procWrites with
          | some l => some l
          | none => coreMemFirstLocMeeting initWrites procTriggers

def coreMemDeclInitProcObligations (ci : PExpr → Option Int)
    (fns : List PFunction) (ps : List CoreMemProc) (ordinal : Nat)
    (name : String) (expr : PExpr) : Nat → List CoreMemProc → List CoreMemScheduleObligation
  | _, [] => []
  | j, p :: rest =>
      let here :=
        if coreMemDeclInitProcess p then
          match coreMemDeclInitProcHit ci fns p name expr with
          | none => []
          | some signal =>
              [{ kind := "Schedule:declaration-initializer", signal,
                 first := 0, second := j,
                 firstLabel := s!"declaration initializer '{name}'",
                 secondLabel := p.describe, region := "time-zero",
                 message := s!"declaration initializer '{name}' and process {j} ({p.describe}) can both be active in the time-zero region; one writes '{signal}' and the other reads, writes or waits on it, and no fixed-order exemption has been proved (IEEE 1800-2023 §§4.4-4.7 and 6.8): the order is treated as open" }]
        else []
      here ++ coreMemDeclInitProcObligations ci fns ps ordinal name expr (j + 1) rest

def coreMemDeclInitScheduleObligations (ci : PExpr → Option Int)
    (fns : List PFunction) (ps : List CoreMemProc)
    : List (String × PExpr × Nat) → Nat → List CoreMemScheduleObligation
  | [], _ => []
  | (name, expr, _) :: rest, ordinal =>
      coreMemDeclInitProcObligations ci fns ps ordinal name expr 0 ps ++
        coreMemDeclInitScheduleObligations ci fns ps rest (ordinal + 1)

/-- The schedule obligations of a design: one entry per pair. -/
def coreMemScheduleObligations (env : IEnv) (d : PDesign) (ps : List CoreMemProc) :
    List CoreMemScheduleObligation :=
  let arr := ps.toArray
  let desc := fun (i : Nat) => match arr[i]? with
    | some p => p.describe
    | none => "?"
  (coreMemSchedulePairs (coreMemConstIdx env) (coreMemProcFnReads env.functions) d ps).map fun pr =>
    { kind := pr.label, signal := pr.signal, first := pr.first, second := pr.second,
      region := pr.region,
      message := match pr.region with
        | "cap" => s!"processes {pr.first} ({desc pr.first}) and {pr.second} ({desc pr.second}) are still pending when the round cap is hit in a step ({pr.step}), one writing what the other reads, waits on or writes: the order is treated as open (IEEE 1800-2023 §§4.4-4.7)"
        | "unread" => s!"processes {pr.first} ({desc pr.first}) and {pr.second} ({desc pr.second}): one of them is a process the analyser cannot read (canonical E refuses it at start), so the order is treated as open"
        | "region-order" => s!"processes {pr.first} ({desc pr.first}) and {pr.second} ({desc pr.second}): the second is woken through a blocking write of a clocked process and reads '{pr.signal}', which the first writes by NBA; the standard runs it before the NBA update (§§4.4, 4.5, 10.4.1), canonical E after it: the order is open and E1 is not applied"
        | _ => s!"processes {pr.first} ({desc pr.first}) and {pr.second} ({desc pr.second}) can both be pending in the {pr.region} region of a step ({pr.step}); one writes '{pr.signal}' and the other reads or writes it, and no exemption (E1 fixed and implemented order, E2 computed stateless cone, E3 never co-enabled) applies: the order is open (IEEE 1800-2023 §§4.4-4.7)" }

/-- Where the three gated scheduling checks keep refusing, as on master, because canonical
E's answer is not known to be one the standard allows (issue 13 round 6, decisions Q1 and
F6): the W4 family on the loader's process list (see `coreMemW4Pairs`), or an always_comb /
always_latch that calls a user function. -/
def coreMemW4FamilyB (env : IEnv) (d : PDesign) (generated : List PProcess) : Bool :=
  let ps := (d.processes.map (CoreMemProc.ofPProcessAt env)) ++
    (d.primitives.map CoreMemProc.ofPPrimitive) ++ (generated.map (CoreMemProc.ofPProcessAt env))
  !(coreMemW4Pairs (coreMemConstIdx env) (coreMemProcFnReads env.functions) ps).isEmpty ||
    -- An always_comb / always_latch that calls a user function reading the design's state:
    -- canonical E's executor does not wake it on what the function's body reads (IEEE
    -- 1800-2023 §9.2.2.2 does), so its answer is not known to be right there either (issue 13
    -- round 6, F6; case i44).
    ps.any fun p => match p with
      | .comb _ | .latch _ => !(coreMemProcFnStateReads env.functions p).isEmpty
      | _ => false

/-! ## Instantiation (issue 13)

Owner ruling 2026-11-29: a scheduling race is a proof obligation plus a loud
status, never a load-time refusal.  Three of canonical E's scheduling refusals
are therefore GATED in the instantiation below, which is master's single body
with `coreMemScheduleGate refuseSchedule` around three checks:

* `Event:time-zero` for an input edge beside the always_comb time-zero
  activation (`coreMemInputEdgeWithCombTimeZeroViol`, IEEE 1800-2023 §§4.7,
  9.2.2.2.2).  Its own race does not arise in a run (a run starts with
  `CoreMemDesign.startState`, where no input changes at time zero);
* `Schedule:preemptive` (`coreMemPreemptiveBlockingViolReport`, §4.7);
* `Event:time-zero` for an event source written inside the design at time zero
  (`coreMemTimeZeroEventSourceViol`, §§4.7, 9.4.2).

What the three checks guarded is covered by the one obligation definition
(`coreMemScheduleObligations`): every pair of processes whose order the standard
leaves open in some step is an obligation unless an exemption (E1-E3) proves the
order does not matter.  The other scheduling refusals of the loader (same-edge
blocking reads, `Event:edge-blocking-race`; same-event multiple writes,
`Event:multiple-write`; ...) are unchanged and still refuse.

With `refuseSchedule := true` the instantiation is the pre-change one
(`PDesign.instantiateCoreMemFromRefusing`, retained).  With `false` it is the
current `PDesign.instantiateCoreMemFrom`: the design loads and the recorded
conditions are in `CoreMemDesign.scheduleObligations`.  Every other check, the
other scheduling ones included, is unchanged.
`PDesign.instantiateCoreMemFrom_eq_or_gated` states exactly what changed. -/

/-- A gate on one scheduling check: `true` keeps the check as a refusal.  It matches the
check first, so a check that passes (`none`) needs no evaluation of the gate (the loader
tactics normalize the instantiation by unfolding, and the gate's predicate is not one they
can evaluate). -/
def coreMemScheduleGate (refuse : Bool) : Option (String × String) → Option (String × String)
  | none => none
  | some r =>
      match refuse with
      | true => some r
      | false => none

theorem coreMemScheduleGate_none (refuse : Bool) :
    coreMemScheduleGate refuse none = none := by
  cases refuse <;> rfl

/-- Canonical E's instantiation with the three gated scheduling checks as refusals
(`true`) or as recorded conditions (`false`). -/
def PDesign.instantiateCoreMemFromGated (refuseSchedule : Bool) (envI : IEnv) (d : PDesign)
    (args : List Int) (iterFuel : Nat := 4096) : Res CoreMemDesign := do
  if args.length != d.params.length then
    .unsupported s!"parameter arity: got {args.length}, want {d.params.length}"
  else
    -- Constant functions are evaluated while binding parameter and localparam
    -- defaults.  Carry the parser-retained declarations into that scope
    -- before the first bind; attaching them only after `bindLocals` makes a
    -- module-local call look like an unsupported `CallExpression` even though
    -- its source-shaped pure function is admitted by the constant tier.
    let envI := { envI with functions := d.functions }
    let envP ← bindPackageEnums envI d.enums
    let envP ← bindPackageParams envP d.packageParams
    let env0 ← bindParamsRes envP d.params args
    let env1 ← bindLocals env0 d.localParams d.decls
    let env2 ← bindEnums env1 d.enums
    let pws ← typedParamWidthsE env2
      (d.params.map (fun p => (p.name, p.type?))
        ++ d.localParams.map (fun lp => (lp.name, lp.type?)))
    let env2 := { env2 with pwidths := pws }
    let env2 := { env2 with dims := dimTableFast env2 d.decls }
    let _ ← match d.narrowTargetExprWidthRefusal { env2 with functions := d.functions } with
      | some msg => Res.unsupported msg
      | none => .ok ()
    let env2 := { env2 with functions := d.functions }
    let (generatedDecls, _) ← coreMemGeneratedDeclsList env2 iterFuel {} d.generates
    let localDecls := d.processes.flatMap coreMemLocalDeclsProc
    let sourceNames := (d.decls ++ generatedDecls ++ localDecls).map (·.name)
    let metadataForSource := d.netMetadata.filter (fun md => !md.generated)
    let sourceDecls := d.decls ++ generatedDecls ++ localDecls ++ coreMemMetadataDecls metadataForSource
    if !coreMemDeclNamesUnique sourceDecls then
      .unsupported "UnpackedDecl:generate-scope: active generate declarations contain duplicate names"
    else
      -- Net metadata declarations are source-shaped packed declarations too.
      -- Keep them in the same geometry table used by assignment targets so a
      -- generated port driver resolves `+:`, `-:` and constant ranges through
      -- the ordinary declared-range path (IEEE 1800-2023 §§7.4.6, 11.5.1).
      let env2 := { env2 with dims := dimTableFast env2 sourceDecls }
      let (generatedRaw, _) ← coreMemExpandList env2 iterFuel {} d.generates
      let allForNet := d.processes ++ generatedRaw
      let generated := coreMemDropGeneratedNetMarkers d generatedRaw
      let generatedMetadataOk := d.netMetadata.all (fun md =>
        !md.generated || !sourceNames.contains md.name ||
          coreMemNetMetadataAllowed md || coreMemNetDriverAllowed md allForNet)
      if !generatedMetadataOk then
        .unsupported "NetSymbol:net-z:generate: generated net metadata does not prove a supported §6.6 net shape"
      else match coreMemPrimitiveInitialInputViol d generated with
      | true =>
          .unsupported
            "Primitive:initial-input: IEEE 1800-2023 §§4.4-4.7 and 28: a primitive input is written by a time-zero initial process; canonical E does not yet replay the primitive after the Active-region write"
      | false => match coreMemPrimitiveDerivedStartupViol d generated with
      | true =>
          .unsupported
            "Event:primitive-startup-edge: IEEE 1800-2023 §§4.4/4.5: a primitive output establishes an edge-controlled clock during time-zero settling; canonical E does not yet model that startup Active event"
      | false => match coreMemEventSourceMultiWriteViol d generated with
        | some (kind, msg) => .unsupported s!"{kind}: {msg}"
        | none =>
          match coreMemEdgeMultipleWriteViol d generated with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none => match coreMemEdgeBlockingReadRaceViol d generated with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none => match coreMemLevelEventReactiveViolReport d generated with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none => match coreMemScheduleGate (refuseSchedule || coreMemW4FamilyB envP d generated) (coreMemInputEdgeWithCombTimeZeroViol d generated) with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none => match coreMemScheduleGate (refuseSchedule || coreMemW4FamilyB envP d generated) (coreMemPreemptiveBlockingViolReport d generated) with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none => match coreMemScheduleGate (refuseSchedule || coreMemW4FamilyB envP d generated) (coreMemTimeZeroEventSourceViol d generated) with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none =>
            let allProcesses := d.processes ++ generated
            let decls0 ← buildScalarDecls1 env2 (d.decls ++ generatedDecls ++ localDecls)
            let scalarWidths := decls0.map (fun dc : Decl => (dc.name, dc.width))
            let automaticWidths := allProcesses.flatMap coreMemAutomaticWidthsProc
            let memoryWidths ← coreMemMemoryWidths1
              { env2 with widths := scalarWidths } (d.decls ++ generatedDecls) 0
            -- Automatic locals are activation-scoped, so they stay out of the
            -- design declaration table.  Their source widths nevertheless
            -- belong in the guard's bit-set environment.  Put scalar widths
            -- first so a module declaration wins if a local shadows its name
            -- in another process.  Memory element widths are included because
            -- array roots are valid read/write windows in the same guard.
            -- Unknown names remain a named refusal.
            let selfReadEnv :=
              { env2 with widths := scalarWidths ++ memoryWidths ++ automaticWidths }
            match coreMemUnsupportedProcViol allProcesses with
            | some kind =>
                .unsupported s!"{kind}: unsupported process statement is outside canonical E's evaluator"
            | none => match coreMemCombSelfReadViolEnv selfReadEnv allProcesses with
            | some name =>
                .unsupported s!"AlwaysComb:self-read: 9.2.2.2.1: always_comb reads '{name}' before writing it; canonical E refuses the simulator-dependent startup value"
            | none =>
              let decls := decls0 ++ (coreMemNetDecls d allForNet).filter
                (fun dc => !sourceNames.contains dc.name)
              let envP := { env2 with widths := decls.map (fun dc : Decl => (dc.name, dc.width)) }
              let envP := { envP with declSigned := d.decls.map (fun pd : PDecl => (pd.name, pd.isSigned)) }
              let aggregates ← buildAggDecls1 envP (d.decls ++ generatedDecls) 0
              let latchEnv := { envP with widths := envP.widths ++ memoryWidths ++ automaticWidths }
              match coreMemLatchSelfReadViol allProcesses latchEnv aggregates with
              | some name =>
                  .unsupported s!"AlwaysLatch:self-read: 9.2.2.3: always_latch reads '{name}' before writing it; canonical E refuses the simulator-dependent activation value"
              | none =>
                  let eventViol := if coreMemHasEventProcess allProcesses then
                    coreMemEventSelfReadViol allProcesses
                  else none
                  match eventViol with
                  | some name =>
                      .unsupported s!"AlwaysEvent:self-write: 9.4.2: explicit event control includes '{name}', which the body reads before a blocking write; canonical E refuses self-trigger reactivation"
                  | none =>
                  if coreMemHasEdgeProc allProcesses && !coreMemPAssignMemoryTopoB allProcesses then
                    .unsupported "Comb:memory-topology: 10.3/4.5: continuous assignment reads a memory cell driven by itself or a later assignment; canonical E requires topological source order"
                  else match coreMemAssignReactiveChainViol (d.processes ++ generated) with
                  | some name =>
                      .unsupported s!"Comb:dependency-order: 9.2.2.2/9.4.2.2/10.3: reactive output reaches continuous assignment '{name}' and a downstream reactive process; canonical E settles assignments before reactive activation and has no fixed-point scheduler"
                  | none =>
                    match coreMemClockResetViol d generated with
                    | some (kind, msg) => .unsupported s!"{kind}: {msg}"
                    | none =>
                      match coreMemFirstUnsupportedOther d allForNet d.others with
          | some (kind, text) =>
              .unsupported s!"E memory route does not yet admit module member '{kind}' ({text})"
          | none =>
              let inputNames := (d.decls ++ generatedDecls ++ localDecls).filterMap fun pd =>
                if pd.isInput then some pd.name else none
              let allDecls := d.decls ++ generatedDecls ++ localDecls
              let _ ← (match coreMemSignalInitializerDeclName inputNames allDecls with
                | some _ => .unsupported
                    "Initializer:signal-dependent: canonical E does not model time-zero ordering for a static initializer that reads an input (IEEE 1800-2023 §§4.7 and 6.8)"
                | none => .ok () : Res Unit)
              let declInitializers ← coreMemDeclInitializers env2 allDecls
              let elementDecls := sourceDecls.filter (fun pd => pd.aggregate?.isNone)
              let elems ← buildElemsCalls env2 elementDecls
              let memories ← buildMemDecls1 envP (d.decls ++ generatedDecls) 0
              if memories.isEmpty && (d.decls ++ generatedDecls).any (fun pd => !pd.unpackedDims.isEmpty) then
                .unsupported "UnpackedDecl:memory: no one-rank unpacked declaration was admitted"
              else
                let scalar : Elab :=
                  { name := d.name, decls := decls.toArray, procs := #[] }
                let scalarEdge : Elab1 :=
                  { decls := decls.toArray, procs := #[], name := d.name }
                let processes := (d.processes.map (CoreMemProc.ofPProcessAt envP)) ++
                  (d.primitives.map CoreMemProc.ofPPrimitive) ++
                  (generated.map (CoreMemProc.ofPProcessAt envP))
                let resolvedNets := coreMemResolvedNetNames d allForNet
                let result : CoreMemDesign :=
                    { name := d.name, env := envP, elems, scalar := scalar, scalarEdge := scalarEdge,
                      memories := memories.toArray, aggregates := aggregates.toArray,
                      processes := processes.toArray,
                      readmemh := d.readmemh, resolvedNets := resolvedNets,
                      declInitializers := declInitializers,
                      regionOrderGuard := coreMemBlockingDerivedClockViol d generated,
                      scheduleObligations :=
                        coreMemScheduleObligations envP d processes ++
                          coreMemDeclInitScheduleObligations
                            (coreMemConstIdx envP)
                            envP.functions processes declInitializers 0,
                      cellRefs := d.cellRefs }
                .ok { result with compiledAssigns := result.compileAssigns }

/-- Canonical E's instantiation.  The three gated scheduling conditions load; two
are recorded as obligations (`CoreMemDesign.scheduleObligations`). -/
def PDesign.instantiateCoreMemFrom (envI : IEnv) (d : PDesign) (args : List Int)
    (iterFuel : Nat := 4096) : Res CoreMemDesign :=
  PDesign.instantiateCoreMemFromGated false envI d args iterFuel

/-- The pre-2026-11-30 instantiation, retained: the three gated scheduling
conditions are refusals (`Event:time-zero` twice, `Schedule:preemptive`). -/
def PDesign.instantiateCoreMemFromRefusing (envI : IEnv) (d : PDesign) (args : List Int)
    (iterFuel : Nat := 4096) : Res CoreMemDesign :=
  PDesign.instantiateCoreMemFromGated true envI d args iterFuel

/-- `new` agrees with `old`, except where `old` refuses at one of the three gated
checks on some process list, with that check's message. -/
def CoreMemGatedAgree (d : PDesign) (new old : Res CoreMemDesign) : Prop :=
  new = old ∨
    ∃ g r, (coreMemInputEdgeWithCombTimeZeroViol d g = some r ∨
        coreMemPreemptiveBlockingViolReport d g = some r ∨
        coreMemTimeZeroEventSourceViol d g = some r) ∧
      old = .unsupported s!"{r.1}: {r.2}"

theorem CoreMemGatedAgree.refl (d : PDesign) (x : Res CoreMemDesign) :
    CoreMemGatedAgree d x x := Or.inl rfl

theorem CoreMemGatedAgree.bind {α : Type} (d : PDesign) (m : Res α)
    {f g : α → Res CoreMemDesign} (h : ∀ a, CoreMemGatedAgree d (f a) (g a)) :
    CoreMemGatedAgree d (m >>= f) (m >>= g) := by
  cases m with
  | ok a => exact h a
  | timeout => exact Or.inl rfl
  | unsupported msg => exact Or.inl rfl

/-- The walk: the gated body with `false` agrees with the body with `true`. -/
theorem PDesign.instantiateCoreMemFromGated_agree (envI : IEnv) (d : PDesign)
    (args : List Int) (iterFuel : Nat) :
    CoreMemGatedAgree d (PDesign.instantiateCoreMemFromGated false envI d args iterFuel)
      (PDesign.instantiateCoreMemFromGated true envI d args iterFuel) := by
  unfold PDesign.instantiateCoreMemFromGated
  split
  · exact .refl _ _
  · dsimp only
    refine CoreMemGatedAgree.bind d _ fun envP => ?_
    refine CoreMemGatedAgree.bind d _ fun envP' => ?_
    refine CoreMemGatedAgree.bind d _ fun env0 => ?_
    refine CoreMemGatedAgree.bind d _ fun env1 => ?_
    refine CoreMemGatedAgree.bind d _ fun env2 => ?_
    refine CoreMemGatedAgree.bind d _ fun pws => ?_
    split
    · exact .refl _ _
    · simp only [Res.ok_bind, Res.pure_eq]
      refine CoreMemGatedAgree.bind d _ fun gdx => ?_
      rcases gdx with ⟨generatedDecls, _⟩
      dsimp only
      split
      · exact .refl _ _
      · refine CoreMemGatedAgree.bind d _ fun grx => ?_
        rcases grx with ⟨generatedRaw, _⟩
        dsimp only
        split
        · exact .refl _ _
        · generalize coreMemDropGeneratedNetMarkers d generatedRaw = generated
          cases hinit : coreMemPrimitiveInitialInputViol d generated with
          | true => exact .refl _ _
          | false =>
          cases hprim : coreMemPrimitiveDerivedStartupViol d generated with
          | true => exact .refl _ _
          | false =>
            cases h1 : coreMemEventSourceMultiWriteViol d generated with
            | some r => exact .refl _ _
            | none =>
            dsimp only
            cases h2 : coreMemEdgeMultipleWriteViol d generated with
            | some r => exact .refl _ _
            | none =>
            dsimp only
            cases h3 : coreMemEdgeBlockingReadRaceViol d generated with
            | some r => exact .refl _ _
            | none =>
            dsimp only
            cases h4 : coreMemLevelEventReactiveViolReport d generated with
            | some r => exact .refl _ _
            | none =>
            dsimp only
            cases hz : coreMemInputEdgeWithCombTimeZeroViol d generated with
            | some r =>
                rcases r with ⟨k, m⟩
                exact Or.inr ⟨generated, (k, m), Or.inl hz, rfl⟩
            | none =>
            simp only [coreMemScheduleGate_none]
            cases hp : coreMemPreemptiveBlockingViolReport d generated with
            | some r =>
                rcases r with ⟨k, m⟩
                exact Or.inr ⟨generated, (k, m), Or.inr (Or.inl hp), rfl⟩
            | none =>
            simp only [coreMemScheduleGate_none]
            cases ht : coreMemTimeZeroEventSourceViol d generated with
            | some r =>
                rcases r with ⟨k, m⟩
                exact Or.inr ⟨generated, (k, m), Or.inr (Or.inr ht), rfl⟩
            | none =>
            simp only [coreMemScheduleGate_none]
            exact .refl _ _

/-- **What changed (issue 13).**  The current instantiation equals the retained
pre-change one, except where the retained one refuses at one of the three gated
checks (input-edge `Event:time-zero`, `Schedule:preemptive`, design-internal
`Event:time-zero`) on the instantiated process list `g`: there it refuses with
that check's message `r`, and the current one goes on to the remaining
(unchanged) checks and, if they pass, loads the design with the recorded
conditions in `scheduleObligations`. -/
theorem PDesign.instantiateCoreMemFrom_eq_or_gated (envI : IEnv) (d : PDesign)
    (args : List Int) (iterFuel : Nat) :
    PDesign.instantiateCoreMemFrom envI d args iterFuel =
        PDesign.instantiateCoreMemFromRefusing envI d args iterFuel ∨
      ∃ g r, (coreMemInputEdgeWithCombTimeZeroViol d g = some r ∨
          coreMemPreemptiveBlockingViolReport d g = some r ∨
          coreMemTimeZeroEventSourceViol d g = some r) ∧
        PDesign.instantiateCoreMemFromRefusing envI d args iterFuel =
          .unsupported s!"{r.1}: {r.2}" :=
  PDesign.instantiateCoreMemFromGated_agree envI d args iterFuel


theorem PDesign.instantiateCoreMemFrom_of_refusing_ok {envI : IEnv} {d : PDesign}
    {args : List Int} {iterFuel : Nat} {E : CoreMemDesign}
    (h : PDesign.instantiateCoreMemFromRefusing envI d args iterFuel = .ok E) :
    PDesign.instantiateCoreMemFrom envI d args iterFuel = .ok E := by
  rcases PDesign.instantiateCoreMemFrom_eq_or_gated envI d args iterFuel with h' | ⟨_, _, _, h'⟩
  · exact h'.trans h
  · rw [h] at h'; cases h'

/-- The gated preemption check's kind. -/
theorem coreMemPreemptiveBlockingViolReport_kind {d : PDesign} {g : List PProcess}
    {r : String × String} (h : coreMemPreemptiveBlockingViolReport d g = some r) :
    r.1 = "Schedule:preemptive" := by
  unfold coreMemPreemptiveBlockingViolReport at h
  split at h
  · cases h; rfl
  · cases h

/-- The gated time-zero check's kind. -/
theorem coreMemInputEdgeWithCombTimeZeroViol_kind {d : PDesign} {g : List PProcess}
    {r : String × String} (h : coreMemInputEdgeWithCombTimeZeroViol d g = some r) :
    r.1 = "Event:time-zero" := by
  unfold coreMemInputEdgeWithCombTimeZeroViol at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- The gated design-internal time-zero check's kind. -/
theorem coreMemTimeZeroEventSourceViol_kind {d : PDesign} {g : List PProcess}
    {r : String × String} (h : coreMemTimeZeroEventSourceViol d g = some r) :
    r.1 = "Event:time-zero" := by
  unfold coreMemTimeZeroEventSourceViol at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-! ## Expressions -/

mutual

/-- Whether an expression contains a parser-native aggregate member read.
This is named separately from `hasFunctionCall`: the clocked and comb scalar
profiles refuse aggregate storage because their theorem state has no aggregate
store, even though the legacy function-free gate also classifies it as outside
its fragment. -/
def LeanModels.Sv.PExpr.hasAggregateMember : PExpr → Bool
  | .aggregateMember .. | .packageAggElem .. => true
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => LeanModels.Sv.PExpr.hasAggregateMember a
  | .binary _ a b => LeanModels.Sv.PExpr.hasAggregateMember a ||
      LeanModels.Sv.PExpr.hasAggregateMember b
  | .ternary c a b => LeanModels.Sv.PExpr.hasAggregateMember c ||
      LeanModels.Sv.PExpr.hasAggregateMember a || LeanModels.Sv.PExpr.hasAggregateMember b
  | .concat xs | .functionCall _ xs => PExpr.hasAggregateMemberList xs
  | .bitSel a b | .repl a b => LeanModels.Sv.PExpr.hasAggregateMember a ||
      LeanModels.Sv.PExpr.hasAggregateMember b
  | .partSel a b c => LeanModels.Sv.PExpr.hasAggregateMember a ||
      LeanModels.Sv.PExpr.hasAggregateMember b || LeanModels.Sv.PExpr.hasAggregateMember c
  | .arrayElem _ indices => PExpr.hasAggregateMemberList indices
  | .arrayPart _ indices _ a b => PExpr.hasAggregateMemberList indices ||
      LeanModels.Sv.PExpr.hasAggregateMember a || LeanModels.Sv.PExpr.hasAggregateMember b
  | .lit _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .fill _ | .unsupported .. => false

def LeanModels.Sv.PExpr.hasAggregateMemberList : List PExpr → Bool
  | [] => false
  | x :: xs => LeanModels.Sv.PExpr.hasAggregateMember x ||
      LeanModels.Sv.PExpr.hasAggregateMemberList xs

def LeanModels.Sv.PExpr.hasMemoryRead : PExpr → Bool
  | .arrayElem .. | .arrayPart .. => true
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => LeanModels.Sv.PExpr.hasMemoryRead a
  | .binary _ a b => LeanModels.Sv.PExpr.hasMemoryRead a || LeanModels.Sv.PExpr.hasMemoryRead b
  | .ternary c a b => LeanModels.Sv.PExpr.hasMemoryRead c ||
      LeanModels.Sv.PExpr.hasMemoryRead a || LeanModels.Sv.PExpr.hasMemoryRead b
  | .concat xs => PExpr.hasMemoryReadList xs
  | .functionCall _ xs => PExpr.hasMemoryReadList xs
  | .bitSel a b | .repl a b => LeanModels.Sv.PExpr.hasMemoryRead a ||
      LeanModels.Sv.PExpr.hasMemoryRead b
  | .partSel a b c => LeanModels.Sv.PExpr.hasMemoryRead a ||
      LeanModels.Sv.PExpr.hasMemoryRead b || LeanModels.Sv.PExpr.hasMemoryRead c
  | .aggregateMember .. | .packageAggElem .. => true
  | .lit _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .fill _ | .unsupported .. => false

def LeanModels.Sv.PExpr.hasMemoryReadList : List PExpr → Bool
  | [] => false
  | x :: xs => LeanModels.Sv.PExpr.hasMemoryRead x ||
      LeanModels.Sv.PExpr.hasMemoryReadList xs

def LeanModels.Sv.PExpr.hasFunctionCall : PExpr → Bool
  | .functionCall _ _ => true
  | .sysCall _ _ => true
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .reduce _ a | .cast _ a => LeanModels.Sv.PExpr.hasFunctionCall a
  | .binary _ a b => LeanModels.Sv.PExpr.hasFunctionCall a ||
      LeanModels.Sv.PExpr.hasFunctionCall b
  | .ternary c a b => LeanModels.Sv.PExpr.hasFunctionCall c ||
      LeanModels.Sv.PExpr.hasFunctionCall a || LeanModels.Sv.PExpr.hasFunctionCall b
  | .concat xs => PExpr.hasFunctionCallList xs
  | .bitSel a b | .repl a b => LeanModels.Sv.PExpr.hasFunctionCall a ||
      LeanModels.Sv.PExpr.hasFunctionCall b
  | .partSel a b c => LeanModels.Sv.PExpr.hasFunctionCall a ||
      LeanModels.Sv.PExpr.hasFunctionCall b || LeanModels.Sv.PExpr.hasFunctionCall c
  | .arrayElem _ indices => PExpr.hasFunctionCallList indices
  | .arrayPart _ indices _ a b => PExpr.hasFunctionCallList indices ||
      LeanModels.Sv.PExpr.hasFunctionCall a || LeanModels.Sv.PExpr.hasFunctionCall b
  -- The scalar/memory cycle refinement theorem does not carry the aggregate
  -- store.  Classify this source-shaped read as outside that theorem's
  -- function-free fragment, while canonical E evaluates it through
  -- `evalAggregateMember` above.
  | .aggregateMember .. | .packageAggElem .. => true
  | .lit _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .fill _ | .unsupported .. => false

def LeanModels.Sv.PExpr.hasFunctionCallList : List PExpr → Bool
  | [] => false
  | x :: xs => LeanModels.Sv.PExpr.hasFunctionCall x ||
      LeanModels.Sv.PExpr.hasFunctionCallList xs
end

/-! Reserved size casts are parser function-call-shaped in some envelopes, but
they are expression operators rather than user subroutines.  Keep ordinary
calls on the function evaluator while routing expressions containing only
size casts through the source-shaped evaluator. -/
mutual
def LeanModels.Sv.PExpr.hasUserFunctionCall : PExpr → Bool
  | .functionCall name args =>
      (name != sizeCastName) || PExpr.hasUserFunctionCallList args
  | .sysCall _ _ => true
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .reduce _ a | .cast _ a => LeanModels.Sv.PExpr.hasUserFunctionCall a
  | .binary _ a b => LeanModels.Sv.PExpr.hasUserFunctionCall a ||
      LeanModels.Sv.PExpr.hasUserFunctionCall b
  | .ternary c a b => LeanModels.Sv.PExpr.hasUserFunctionCall c ||
      LeanModels.Sv.PExpr.hasUserFunctionCall a ||
      LeanModels.Sv.PExpr.hasUserFunctionCall b
  | .concat xs => PExpr.hasUserFunctionCallList xs
  | .bitSel a b | .repl a b => LeanModels.Sv.PExpr.hasUserFunctionCall a ||
      LeanModels.Sv.PExpr.hasUserFunctionCall b
  | .partSel a b c => LeanModels.Sv.PExpr.hasUserFunctionCall a ||
      LeanModels.Sv.PExpr.hasUserFunctionCall b ||
      LeanModels.Sv.PExpr.hasUserFunctionCall c
  | .arrayElem _ indices => PExpr.hasUserFunctionCallList indices
  | .arrayPart _ indices _ a b => PExpr.hasUserFunctionCallList indices ||
      LeanModels.Sv.PExpr.hasUserFunctionCall a ||
      LeanModels.Sv.PExpr.hasUserFunctionCall b
  | .aggregateMember .. | .packageAggElem .. => true
  | .lit _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .fill _ | .unsupported .. => false

def LeanModels.Sv.PExpr.hasUserFunctionCallList : List PExpr → Bool
  | [] => false
  | x :: xs => LeanModels.Sv.PExpr.hasUserFunctionCall x ||
      LeanModels.Sv.PExpr.hasUserFunctionCallList xs
end

mutual
def LeanModels.Sv.PExpr.hasSizeCast : PExpr → Bool
  | .functionCall name args => name == sizeCastName || PExpr.hasSizeCastList args
  | .sysCall _ a => PExpr.hasSizeCast a
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .reduce _ a | .cast _ a => LeanModels.Sv.PExpr.hasSizeCast a
  | .binary _ a b => LeanModels.Sv.PExpr.hasSizeCast a ||
      LeanModels.Sv.PExpr.hasSizeCast b
  | .ternary c a b => LeanModels.Sv.PExpr.hasSizeCast c ||
      LeanModels.Sv.PExpr.hasSizeCast a || LeanModels.Sv.PExpr.hasSizeCast b
  | .concat xs => PExpr.hasSizeCastList xs
  | .bitSel a b | .repl a b => LeanModels.Sv.PExpr.hasSizeCast a ||
      LeanModels.Sv.PExpr.hasSizeCast b
  | .partSel a b c => LeanModels.Sv.PExpr.hasSizeCast a ||
      LeanModels.Sv.PExpr.hasSizeCast b || LeanModels.Sv.PExpr.hasSizeCast c
  | .arrayElem _ indices => PExpr.hasSizeCastList indices
  | .arrayPart _ indices _ a b => PExpr.hasSizeCastList indices ||
      LeanModels.Sv.PExpr.hasSizeCast a || LeanModels.Sv.PExpr.hasSizeCast b
  | .aggregateMember .. | .packageAggElem .. | .lit _ | .ident _
  | .paramRef .. | .genvarRef _ | .enumRef .. | .int _ | .typeBits ..
  | .fill _ | .unsupported .. => false

def LeanModels.Sv.PExpr.hasSizeCastList : List PExpr → Bool
  | [] => false
  | x :: xs => PExpr.hasSizeCast x || PExpr.hasSizeCastList xs
end
mutual
def coreMemHasDeclaredPackedBitBase (E : CoreMemDesign) : PExpr → Bool
  | .ident n => E.elems.any (fun p => p.1 == n && p.2 == 1) &&
      !E.cellRefs.any (fun r => r.base == n)
  | _ => false

def coreMemHasRuntimeBitIndex : PExpr → Bool
  | .lit _ | .int _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. => true
  | .binary _ a b => coreMemHasRuntimeBitIndex a && coreMemHasRuntimeBitIndex b
  | _ => false

def coreMemHasFlatCellRead (E : CoreMemDesign) : PExpr → Bool
  | .ident n => E.cellRefs.any (fun r => r.name == n)
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => coreMemHasFlatCellRead E a
  | .binary _ a b | .repl a b =>
      coreMemHasFlatCellRead E a || coreMemHasFlatCellRead E b
  | .bitSel a b =>
      coreMemHasFlatCellRead E a || coreMemHasFlatCellRead E b ||
      (coreMemHasDeclaredPackedBitBase E a && coreMemHasRuntimeBitIndex b)
  | .partSel a b c | .ternary a b c =>
      coreMemHasFlatCellRead E a || coreMemHasFlatCellRead E b || coreMemHasFlatCellRead E c
  | .concat xs | .functionCall _ xs => coreMemHasFlatCellReadList E xs
  | .arrayElem _ xs => coreMemHasFlatCellReadList E xs
  | .arrayPart _ xs _ a b =>
      coreMemHasFlatCellReadList E xs || coreMemHasFlatCellRead E a || coreMemHasFlatCellRead E b
  | .aggregateMember _ path => coreMemHasFlatCellReadPath E path
  | .packageAggElem _ _ index => coreMemHasFlatCellRead E index
  | .lit _ | .typeBits _ _ | .paramRef .. | .genvarRef _ | .enumRef ..
  | .int _ | .fill _ | .unsupported .. => false

def coreMemHasFlatCellReadList (E : CoreMemDesign) : List PExpr → Bool
  | [] => false
  | x :: xs => coreMemHasFlatCellRead E x || coreMemHasFlatCellReadList E xs

def coreMemHasFlatCellReadPath (E : CoreMemDesign) :
    List (Option String × Option PExpr) → Bool
  | [] => false
  | (_, none) :: rest => coreMemHasFlatCellReadPath E rest
  | (_, some e) :: rest => coreMemHasFlatCellRead E e || coreMemHasFlatCellReadPath E rest
end

/-! ## Raw sensitivity for retained implicit processes

Plain `always @*` is sensitive to every value read by its body (§9.4.2.2.2),
including the selected cell and index of a source-shaped memory read.  These
walkers retain the parser expressions; they do not lower a body or collapse a
memory into scalar cells. -/

mutual

def _root_.LeanModels.Sv.PExpr.hasGenvarRef : PExpr → Bool
  | .genvarRef _ => true
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => a.hasGenvarRef
  | .binary _ a b | .bitSel a b | .repl a b => a.hasGenvarRef || b.hasGenvarRef
  | .partSel a b c | .ternary a b c => a.hasGenvarRef || b.hasGenvarRef || c.hasGenvarRef
  | .concat xs | .functionCall _ xs => PExpr.hasGenvarRefList xs
  | .arrayElem _ xs => PExpr.hasGenvarRefList xs
  | .arrayPart _ xs _ a b => PExpr.hasGenvarRefList xs || a.hasGenvarRef || b.hasGenvarRef
  | .aggregateMember _ path => PExpr.hasGenvarRefPath path
  | .packageAggElem _ _ index => index.hasGenvarRef
  | _ => false

def _root_.LeanModels.Sv.PExpr.hasGenvarRefList : List PExpr → Bool
  | [] => false
  | x :: xs => x.hasGenvarRef || PExpr.hasGenvarRefList xs

def _root_.LeanModels.Sv.PExpr.hasGenvarRefPath : List (Option String × Option PExpr) → Bool
  | [] => false
  | (_, none) :: rest => PExpr.hasGenvarRefPath rest
  | (_, some e) :: rest => e.hasGenvarRef || PExpr.hasGenvarRefPath rest

end

mutual

def coreMemReadExprs : PExpr → List PExpr
  | e@(.ident _) => [e]
  | e@(.bitSel (.ident _) idx) => e :: coreMemReadExprs idx
  | e@(.partSel (.ident _) a b) => e :: (coreMemReadExprs a ++ coreMemReadExprs b)
  | e@(.arrayElem _ indices) => e :: coreMemReadExprsList indices
  | e@(.arrayPart _ indices _ a b) =>
      e :: (coreMemReadExprsList indices ++ coreMemReadExprs a ++ coreMemReadExprs b)
  | e@(.aggregateMember _ _) => [e]
  | e@(.packageAggElem _ _ _) => [e]
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => coreMemReadExprs a
  | .binary _ a b | .bitSel a b | .repl a b =>
      coreMemReadExprs a ++ coreMemReadExprs b
  | .partSel a b c | .ternary a b c =>
      coreMemReadExprs a ++ coreMemReadExprs b ++ coreMemReadExprs c
  | .concat xs | .functionCall _ xs => coreMemReadExprsList xs
  | .lit _ | .fill _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .unsupported .. => []

def coreMemReadExprsList : List PExpr → List PExpr
  | [] => []
  | e :: rest => coreMemReadExprs e ++ coreMemReadExprsList rest

def coreMemLhsReadExprs : PLhs → List PExpr
  | .ident _ => []
  | .bitSel _ i => coreMemReadExprs i
  | .partSel _ a b => coreMemReadExprs a ++ coreMemReadExprs b
  | .concat xs => coreMemLhsReadExprsList xs
  | .arrayElem _ indices => coreMemReadExprsList indices
  | .arrayBitSel _ indices bit => coreMemReadExprsList indices ++ coreMemReadExprs bit
  | .arrayPart _ indices _ a b =>
      coreMemReadExprsList indices ++ coreMemReadExprs a ++ coreMemReadExprs b
  | .aggregateMember _ path =>
      (path.filterMap (fun step => step.2)).flatMap coreMemReadExprs

def coreMemLhsReadExprsList : List PLhs → List PExpr
  | [] => []
  | lhs :: rest => coreMemLhsReadExprs lhs ++ coreMemLhsReadExprsList rest

def coreMemStmtReadExprs : PStmt → List PExpr
  | .localDecl _ _ init => init.toList.flatMap coreMemReadExprs
  | .automaticDecl _ _ init => init.toList.flatMap coreMemReadExprs
  | .blockingAssign _ value | .nbaAssign _ value => coreMemReadExprs value
  | .blockingAssignL target value | .nbaAssignL target value =>
      coreMemLhsReadExprs target ++ coreMemReadExprs value
  | .ifStmt cond yes no =>
      coreMemReadExprs cond ++ coreMemStmtReadExprs yes ++ coreMemStmtReadExprsOpt no
  | .block body => coreMemStmtReadExprsList body
  | .forLoop _ init condition step body =>
      coreMemReadExprs init ++ coreMemReadExprs condition ++ coreMemReadExprs step ++
        coreMemStmtReadExprs body
  | .caseStmt subject items default? _ _ =>
      coreMemReadExprs subject ++ coreMemCaseReadExprs items ++
        coreMemStmtReadExprsOpt default?
  | .unsupported .. => []


def coreMemStmtReadExprsOpt : Option PStmt → List PExpr
  | none => []
  | some body => coreMemStmtReadExprs body

def coreMemStmtReadExprsList : List PStmt → List PExpr
  | [] => []
  | stmt :: rest => coreMemStmtReadExprs stmt ++ coreMemStmtReadExprsList rest

def coreMemCaseReadExprs : List (List PExpr × PStmt) → List PExpr
  | [] => []
  | (patterns, body) :: rest =>
      coreMemReadExprsList patterns ++ coreMemStmtReadExprs body ++
        coreMemCaseReadExprs rest

end

mutual

def coreMemAutomaticNamesFuel : Nat → PStmt → List String
  | 0, _ => []
  | n + 1, .automaticDecl name _ _ => [name]
  | n + 1, .localDecl _ _ _ => []
  | n + 1, .blockingAssign _ _ => []
  | n + 1, .nbaAssign _ _ => []
  | n + 1, .unsupported _ _ => []
  | n + 1, .blockingAssignL _ _ => []
  | n + 1, .nbaAssignL _ _ => []
  | n + 1, .ifStmt _ yes none => coreMemAutomaticNamesFuel n yes
  | n + 1, .ifStmt _ yes (some no) =>
      coreMemAutomaticNamesFuel n yes ++ coreMemAutomaticNamesFuel n no
  | n + 1, .block body => coreMemAutomaticNamesListFuel n body
  | n + 1, .forLoop _ _ _ _ body => coreMemAutomaticNamesFuel n body
  | n + 1, .caseStmt _ items default? _ _ =>
      coreMemAutomaticNamesCaseFuel n items ++
        default?.toList.flatMap (coreMemAutomaticNamesFuel n)

def coreMemAutomaticNamesListFuel : Nat → List PStmt → List String
  | 0, _ => []
  | n + 1, [] => []
  | n + 1, stmt :: rest =>
      coreMemAutomaticNamesFuel n stmt ++ coreMemAutomaticNamesListFuel n rest

def coreMemAutomaticNamesCaseFuel : Nat → List (List PExpr × PStmt) → List String
  | 0, _ => []
  | n + 1, [] => []
  | n + 1, (_, body) :: rest =>
      coreMemAutomaticNamesFuel n body ++ coreMemAutomaticNamesCaseFuel n rest

end

def coreMemAutomaticNames (stmt : PStmt) : List String :=
  coreMemAutomaticNamesFuel 4096 stmt

def coreMemAutomaticNamesList (stmts : List PStmt) : List String :=
  coreMemAutomaticNamesListFuel 4096 stmts

def coreMemAutomaticNamesCase (items : List (List PExpr × PStmt)) : List String :=
  coreMemAutomaticNamesCaseFuel 4096 items

/-- A raw implicit event control (§9.4.2.2) keeps the whole variable. -/
private def coreMemImplicitRead : PExpr → PExpr
  | .bitSel (.ident n) _ | .partSel (.ident n) _ _ => .ident n
  | e => e

def coreMemExternalReadExprs (body : PStmt) : List PExpr :=
  let locals := coreMemAutomaticNames body
  ((coreMemStmtReadExprs body).map coreMemImplicitRead).filter fun expr =>
    match expr with
    | .ident name => !locals.contains name
    | _ => true

private def coreMemCombTargets (body : PStmt) : List PLhs :=
  (coreMemStmtWriteLhss body).flatMap coreMemLhsParts

private def coreMemPackedTarget : PLhs → Bool
  | .bitSel .. | .partSel .. => true
  | _ => false

/-- §9.2.2.2.1. A whole write excludes the root. For a partially written
packed variable, keep the prefix until the element stride, parameter
values and declaration width are available. Index reads occur separately. -/
def coreMemCombExternalReadExprs (body : PStmt) : List PExpr :=
  let locals := coreMemAutomaticNames body
  let targets := coreMemCombTargets body
  (coreMemStmtReadExprs body).filterMap fun expr =>
    match coreMemImplicitRead expr with
    | .ident n =>
        if locals.contains n then none else
        let writes := targets.filter (fun t => coreMemLhsRoot t == n)
        if writes.isEmpty then some (.ident n)
        else if writes.all coreMemPackedTarget then some expr
        else none
    | _ => some expr

/-- Both the compiled and uncached paths use the same elaborated windows.
For a variable index, its longest static prefix is the whole variable.
Use the ordinary target and expression geometry, including the stride of
a multidimensional packed element, before subtracting the written bits. -/
private def coreMemCombScalarRead (env : IEnv) (elems : List (String × Nat))
    (targets : List PLhs) (expr : PExpr) : List Expr2 :=
  match coreMemImplicitRead expr with
  | .ident n =>
      let writes := targets.filter (fun t => coreMemLhsRoot t == n)
      if writes.isEmpty then [.ident n] else
      match writes.mapM (instLhsLeaf2 env elems) with
      | .error why => [.unsupported "Assign" why]
      | .ok lhs =>
          let wd := coreMemBitWd env
          let written := lhs.flatMap fun p => p.1.mayW wd
          let read := match instExpr2 env elems none expr with
            | e@(.slice (.ident _) _ _) => e
            | _ => Expr2.ident n
          (coreMemBitUnread written (read.rdW wd)).map fun (name, lo, width) =>
            .slice (.ident name) lo width
  | _ => [instExpr2 env elems none expr]

def coreMemScalarRead (e : PExpr) : Bool :=
  match coreMemImplicitRead e with
  | .ident _ => true
  | _ => !LeanModels.Sv.PExpr.hasMemoryRead e && !LeanModels.Sv.PExpr.hasFunctionCall e


/-! The ordinary E entry is defined after the source-shaped sensitivity
walkers so its derived cache is built once at instantiation, never in a cycle.
The source nodes remain in `CoreMemProc`; this is an evaluator cache only. -/

def CoreMemDesign.compileCombReads (E : CoreMemDesign) :
    Array (Option (List Expr2)) :=
  E.processes.map fun p =>
    match p with
    | .comb body =>
        let reads := coreMemCombExternalReadExprs body
        if reads.all coreMemScalarRead then
          some (reads.flatMap (coreMemCombScalarRead E.env E.elems (coreMemCombTargets body)))
        else none
    | _ => none

def CoreMemDesign.compileImplicitReads (E : CoreMemDesign) :
    Array (Option (List Expr2)) :=
  E.processes.map fun p =>
    match p with
    | .implicit body =>
        let reads := coreMemExternalReadExprs body
        if reads.all (fun e => !LeanModels.Sv.PExpr.hasMemoryRead e &&
            !LeanModels.Sv.PExpr.hasFunctionCall e) then
          some (reads.map (instExpr2 E.env E.elems none))
        else none
    | _ => none

/-- Canonical E's instantiation before the loop containment check: the old side of
`PDesign.instantiateCoreMem_eq_of_loopsCert`. -/
def PDesign.instantiateCoreMemUnchecked (d : PDesign) (args : List Int)
    (iterFuel : Nat := 4096) : Res CoreMemDesign := do
  let result ← PDesign.instantiateCoreMemFrom { int32 := true, exactLoops := true } d args iterFuel
  .ok { result with
    compiledCombReads := result.compileCombReads
    compiledImplicitReads := result.compileImplicitReads }

/-- Containment: an edge or event process runs its loops through `execStmtFuel`, whose header
evaluator is the unbounded `forValues2`; every such loop must carry the range certificate
(`PStmt.loopsCert`, Param2.lean).  The other process kinds run `forValues2Route`, exact here. -/
def CoreMemProc.loopsCert (env : IEnv) : CoreMemProc → Bool
  | .edge p => PStmt.loopsCert env p.body
  | .event _ body => PStmt.loopsCert env body
  | _ => true

/-- `CoreMemProc.loopsCert` of every process of a list (structural, so the clocked tactics unfold it
one process at a time). -/
def CoreMemProc.listLoopsCert (env : IEnv) : List CoreMemProc → Bool
  | [] => true
  | p :: ps => CoreMemProc.loopsCert env p && CoreMemProc.listLoopsCert env ps

/-- Every edge and event process of the design carries the loop range certificate at `E.env`. -/
def CoreMemDesign.loopsCert (E : CoreMemDesign) : Bool :=
  CoreMemProc.listLoopsCert E.env E.processes.toList

/-- The loud refusal of a design with an uncertified edge-process loop. -/
def coreMemLoopRefusal : String :=
  "ForLoopStatement:" ++ int32RangeRefusal

/-! A memory-read case subject whose declared element width is below the
comparison width is currently evaluated by the E case arm without the §12.5
extension context. Keep that specific wrong-answer shape loud until the
context-aware evaluator is threaded through the memory route. -/

def coreMemMemorySubjectWidth? (memories : Array CoreMemDecl) : PExpr → Option Nat
  | .arrayElem name _ =>
      memories.find? (fun m => m.source.name == name) |>.map (fun m => m.shape.elemWidth)
  | .arrayPart name _ _ _ _ =>
      memories.find? (fun m => m.source.name == name) |>.map (fun m => m.shape.elemWidth)
  | .resize _ subject | .signedResize _ subject | .cast _ subject =>
      coreMemMemorySubjectWidth? memories subject
  | .unary _ subject | .reduce _ subject | .squash2 _ subject | .sysCall _ subject =>
      coreMemMemorySubjectWidth? memories subject
  | .bitSel subject _ | .partSel subject _ _ =>
      coreMemMemorySubjectWidth? memories subject
  | _ => none

def coreMemCaseMemoryWidthSafe (env : IEnv) (elems : List (String × Nat))
    (memories : Array CoreMemDecl) (subject : PExpr) (items : List (List PExpr × PStmt)) : Bool :=
  match coreMemMemorySubjectWidth? memories subject, caseWidth2 env elems subject items with
  | some own, some compared => own ≥ compared
  | _, _ => true

mutual
def PStmt.caseMemoryWidthsSafe (env : IEnv) (elems : List (String × Nat))
    (memories : Array CoreMemDecl) : PStmt → Bool
  | .caseStmt subject items default? _ _ =>
      coreMemCaseMemoryWidthSafe env elems memories subject items &&
        PStmt.itemsCaseMemoryWidthsSafe env elems memories items &&
        PStmt.optCaseMemoryWidthsSafe env elems memories default?
  | .ifStmt _ yes no => PStmt.caseMemoryWidthsSafe env elems memories yes &&
      PStmt.optCaseMemoryWidthsSafe env elems memories no
  | .block body => PStmt.listCaseMemoryWidthsSafe env elems memories body
  | .forLoop _ _ _ _ body => PStmt.caseMemoryWidthsSafe env elems memories body
  | _ => true

def PStmt.optCaseMemoryWidthsSafe (env : IEnv) (elems : List (String × Nat))
    (memories : Array CoreMemDecl) :
    Option PStmt → Bool
  | none => true
  | some body => PStmt.caseMemoryWidthsSafe env elems memories body

def PStmt.listCaseMemoryWidthsSafe (env : IEnv) (elems : List (String × Nat))
    (memories : Array CoreMemDecl) :
    List PStmt → Bool
  | [] => true
  | body :: rest => PStmt.caseMemoryWidthsSafe env elems memories body &&
      PStmt.listCaseMemoryWidthsSafe env elems memories rest

def PStmt.itemsCaseMemoryWidthsSafe (env : IEnv) (elems : List (String × Nat))
    (memories : Array CoreMemDecl) :
    List (List PExpr × PStmt) → Bool
  | [] => true
  | (_, body) :: rest => PStmt.caseMemoryWidthsSafe env elems memories body &&
      PStmt.itemsCaseMemoryWidthsSafe env elems memories rest
end

def CoreMemProc.caseMemoryWidthsSafe (env : IEnv) (elems : List (String × Nat))
    (memories : Array CoreMemDecl) :
    CoreMemProc → Bool
  | .edge p => PStmt.caseMemoryWidthsSafe env elems memories p.body
  | .initial body | .comb body | .implicit body | .event _ body | .latch body =>
      PStmt.caseMemoryWidthsSafe env elems memories body
  | _ => true

def CoreMemDesign.caseMemoryWidthsSafeList (env : IEnv) (elems : List (String × Nat))
    (memories : Array CoreMemDecl) : List CoreMemProc → Bool
  | [] => true
  | p :: rest =>
      CoreMemProc.caseMemoryWidthsSafe env elems memories p &&
        CoreMemDesign.caseMemoryWidthsSafeList env elems memories rest

/-- The structural traversal is definitionally equivalent to the standard list
`all` result, while remaining reducible on arrays built by the loader. -/
theorem CoreMemDesign.caseMemoryWidthsSafeList_eq_all
    (env : IEnv) (elems : List (String × Nat)) (memories : Array CoreMemDecl)
    (ps : List CoreMemProc) :
    CoreMemDesign.caseMemoryWidthsSafeList env elems memories ps =
      ps.all (CoreMemProc.caseMemoryWidthsSafe env elems memories) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [CoreMemDesign.caseMemoryWidthsSafeList, ih]

def CoreMemDesign.caseMemoryWidthsSafe (E : CoreMemDesign) : Bool :=
  CoreMemDesign.caseMemoryWidthsSafeList E.env E.elems E.memories E.processes.toList

theorem CoreMemDesign.caseMemoryWidthsSafe_eq_all (E : CoreMemDesign) :
    E.caseMemoryWidthsSafe =
      E.processes.toList.all (CoreMemProc.caseMemoryWidthsSafe E.env E.elems E.memories) := by
  exact CoreMemDesign.caseMemoryWidthsSafeList_eq_all E.env E.elems E.memories E.processes.toList

def coreMemCaseMemoryWidthRefusal : String :=
  "CaseStatement:memory-width"

def PDesign.instantiateCoreMem (d : PDesign) (args : List Int)
    (iterFuel : Nat := 4096) : Res CoreMemDesign := do
  let E ← PDesign.instantiateCoreMemUnchecked d args iterFuel
  -- The syntactic pre-check first: a design without an edge-kind loop never forces the
  -- instantiated process bodies (concrete `rfl` proofs of `X.e = .ok E` stay as cheap as before).
  if !d.edgeHasLoop || E.loopsCert then
    if E.caseMemoryWidthsSafe then .ok E else
      .unsupported "CaseStatement:memory-width"
  else .unsupported coreMemLoopRefusal

/-- Outside the changed set (every edge-process loop certified) the instantiation is the old one. -/
theorem PDesign.instantiateCoreMem_eq_of_loopsCert {d : PDesign} {args : List Int} {iterFuel : Nat}
    {E : CoreMemDesign} (h : PDesign.instantiateCoreMemUnchecked d args iterFuel = .ok E)
    (hc : E.loopsCert = true)
    (hk : E.caseMemoryWidthsSafe = true) :
    PDesign.instantiateCoreMem d args iterFuel = .ok E := by
  simp [PDesign.instantiateCoreMem, h, hc, hk]

/-- A design without an edge-kind loop instantiates exactly as before. -/
theorem PDesign.instantiateCoreMem_eq_of_noLoop {d : PDesign} {args : List Int} {iterFuel : Nat}
    {E : CoreMemDesign} (h : PDesign.instantiateCoreMemUnchecked d args iterFuel = .ok E)
    (hd : d.edgeHasLoop = false)
    (hk : E.caseMemoryWidthsSafe = true) :
    PDesign.instantiateCoreMem d args iterFuel = .ok E := by
  simp [PDesign.instantiateCoreMem, h, hd, hk]

/-- A design the instantiation admits is the old instantiation's, and when it has an edge-kind loop,
every edge-process loop is certified. -/
theorem PDesign.instantiateCoreMem_ok {d : PDesign} {args : List Int} {iterFuel : Nat}
    {E : CoreMemDesign} (h : PDesign.instantiateCoreMem d args iterFuel = .ok E) :
    PDesign.instantiateCoreMemUnchecked d args iterFuel = .ok E ∧
      (d.edgeHasLoop = true → E.loopsCert = true) ∧
      E.caseMemoryWidthsSafe = true := by
  unfold PDesign.instantiateCoreMem at h
  cases hu : PDesign.instantiateCoreMemUnchecked d args iterFuel with
  | timeout => simp [hu] at h
  | unsupported m => simp [hu] at h
  | ok E' =>
      rw [hu] at h
      simp only [Res.ok_bind] at h
      split at h
      · rename_i hc
        split at h
        · rename_i hk
          cases h
          exact ⟨rfl, fun hd => by simpa [hd] using hc, hk⟩
        · cases h
      · cases h

/-! The ordinary E entry.  Parameterized unpacked declarations are canonical
E storage, so callers must not silently fall back to the scalar `EDesign2`
view.  The old scalar-only elaboration remains available explicitly as
`instantiateE2Scalar`; this name is the user-facing route for both fixed and
parameter-sized one-rank memories (IEEE 1800-2023 §7.4.2). -/

/-- Master's view of a process: an always @* is an always_comb, as master's ingestion
lowered it (issue 13 round 6, no admission widening). -/
def PProcess.masterView : PProcess → PProcess
  | .alwaysImplicit b => .alwaysComb b
  | p => p

/-- Whether a process list holds an always @* (structural, for the loader tactics). -/
def PDesign.hasImplicitProcess : List PProcess → Bool
  | [] => false
  | .alwaysImplicit _ :: _ => true
  | _ :: rest => PDesign.hasImplicitProcess rest

/-- Master's view of a design (see `PProcess.masterView`). -/
def PDesign.masterView (d : PDesign) : PDesign :=
  { d with processes := d.processes.map PProcess.masterView }

/-- Canonical E's instantiation.  A design with an always @* is admitted only if master's view
of it (the always @* as the always_comb master's ingestion made it) is admitted too: the
always @* semantics of issue 13 changes what a design computes, never what loads (round 6,
F6).  Designs without one are instantiated directly. -/
def PDesign.instantiateE2 (d : PDesign) (args : List Int) (iterFuel : Nat := 4096) :
    Res CoreMemDesign :=
  match PDesign.hasImplicitProcess d.processes with
  | true => do
      let _ ← PDesign.instantiateCoreMem (PDesign.masterView d) args iterFuel
      PDesign.instantiateCoreMem d args iterFuel
  | false => PDesign.instantiateCoreMem d args iterFuel

def evalMemUnary (op : SymUnaryOp) (v : LVec) : Res LVec :=
  match op with
  | .m0 op => .ok (evalUnaryOp op v)
  | .plus => .ok (evalUnaryOp .pos v)
  | .inc | .dec => .unsupported
    "UnaryExpression:incdec: increment/decrement is only a procedural loop step"

def evalMemBin (op : SymBinOp) (a b : LVec) : Res LVec :=
  match op with
  | .m0 op => .ok (evalBinOp op a b)
  | .mul => .ok (evalBinOp .mul a b)
  | .div => .ok (evalBinOp .div a b)
  | .mod => .ok (evalBinOp .rem a b)
  | .pow => .ok (evalBinOp (.pow false false) a b)
  | .shl => .ok (evalBinOp (.shl false) a b)
  | .shr => .ok (evalBinOp (.shr false) a b)
  | .ashl => .ok (evalBinOp (.ashl false) a b)
  | .ashr => .ok (evalBinOp (.ashr false) a b)
  | .slt => .ok (evalBinOp .slt a b)
  | .sle => .ok (evalBinOp .sle a b)
  | .sgt => .ok (evalBinOp .sgt a b)
  | .sge => .ok (evalBinOp .sge a b)
  | .ceq => .ok (evalBinOp .caseEq a b)
  | .cne => .ok (evalBinOp .caseNe a b)
  | .land => .ok (evalBinOp .land a b)
  | .lor => .ok (evalBinOp .lor a b)

def CoreMemDesign.evalScalarLocals (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (ctx : Option Nat) (locals : SvState) (e : PExpr) : Res LVec :=
  let widths := if elems.isEmpty then E.elems else elems
  evalPure2 (locals ++ E.scalar.view st.scalar) (instExpr2 env widths ctx e)

def CoreMemDesign.evalScalar (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (ctx : Option Nat) (e : PExpr) : Res LVec :=
  E.evalScalarLocals env elems st ctx [] e

/-! Function arguments and expression-bodied returns retain the source tree.
The memory bridge rewrites only one-rank memory reads to literal values and
then delegates the resulting expression to the ordinary evaluator. -/
mutual

def CoreMemDesign.evalFunctionMemoryExprRewrite (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState)
    (ordinary : PExpr → Res LVec) : PExpr → Res PExpr
  | .arrayElem name indices => do
      let indices' ← E.evalFunctionMemoryExprRewriteList env elems st ordinary indices
      match E.memDecl? name with
      | some md =>
          let values ← indices'.mapM ordinary
          let signs := indices'.map (PExpr.indexSigned env)
          let some value := st.memory.readPathId md.shape.id signs values
            | .unsupported s!"ArraySel: memory identity for '{name}' is not present"
          .ok (.lit value)
      | none => .ok (.arrayElem name indices')
  | .bitSel base index => do
      let base' ← E.evalFunctionMemoryExprRewrite env elems st ordinary base
      let index' ← E.evalFunctionMemoryExprRewrite env elems st ordinary index
      .ok (.bitSel base' index')
  | .partSel base msb lsb => do
      let base' ← E.evalFunctionMemoryExprRewrite env elems st ordinary base
      let msb' ← E.evalFunctionMemoryExprRewrite env elems st ordinary msb
      let lsb' ← E.evalFunctionMemoryExprRewrite env elems st ordinary lsb
      .ok (.partSel base' msb' lsb')
  | .arrayPart name indices mode msb lsb => do
      let indices' ← E.evalFunctionMemoryExprRewriteList env elems st ordinary indices
      let msb' ← E.evalFunctionMemoryExprRewrite env elems st ordinary msb
      let lsb' ← E.evalFunctionMemoryExprRewrite env elems st ordinary lsb
      if E.memDecl? name |>.isSome then
        .unsupported "ArraySel:part:function-memory"
      else .ok (.arrayPart name indices' mode msb' lsb')
  | .functionCall name args => do
      let args' ← E.evalFunctionMemoryExprRewriteList env elems st ordinary args
      .ok (.functionCall name args')
  | .unary op a => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.unary op a')
  | .binary op a b => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      let b' ← E.evalFunctionMemoryExprRewrite env elems st ordinary b
      .ok (.binary op a' b')
  | .ternary c a b => do
      let c' ← E.evalFunctionMemoryExprRewrite env elems st ordinary c
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      let b' ← E.evalFunctionMemoryExprRewrite env elems st ordinary b
      .ok (.ternary c' a' b')
  | .concat xs => do
      let xs' ← E.evalFunctionMemoryExprRewriteList env elems st ordinary xs
      .ok (.concat xs')
  | .resize w a => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.resize w a')
  | .signedResize w a => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.signedResize w a')
  | .squash2 w a => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.squash2 w a')
  | .sysCall fn a => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.sysCall fn a')
  | .reduce op a => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.reduce op a')
  | .cast signed a => do
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.cast signed a')
  | .repl count a => do
      let count' ← E.evalFunctionMemoryExprRewrite env elems st ordinary count
      let a' ← E.evalFunctionMemoryExprRewrite env elems st ordinary a
      .ok (.repl count' a')
  | .aggregateMember base path => .ok (.aggregateMember base path)
  | .packageAggElem pkg field index => do
      let index' ← E.evalFunctionMemoryExprRewrite env elems st ordinary index
      .ok (.packageAggElem pkg field index')
  | e => .ok e
  termination_by e => sizeOf e
  decreasing_by all_goals (try simp_wf; try omega)

def CoreMemDesign.evalFunctionMemoryExprRewriteList (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState)
    (ordinary : PExpr → Res LVec) : List PExpr → Res (List PExpr)
  | [] => .ok []
  | x :: xs => do
      let x' ← E.evalFunctionMemoryExprRewrite env elems st ordinary x
      let xs' ← E.evalFunctionMemoryExprRewriteList env elems st ordinary xs
      .ok (x' :: xs')
  termination_by xs => sizeOf xs
  decreasing_by all_goals (try simp_wf; try omega)

end

def CoreMemDesign.evalFunctionMemoryExpr (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (ordinary : PExpr → Res LVec)
    (e : PExpr) : Res LVec := do
  let rewritten ← E.evalFunctionMemoryExprRewrite env elems st ordinary e
  ordinary rewritten

def CoreMemDesign.evalFunctionArgs (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (ordinary : PExpr → Res LVec) : List PDecl → List PExpr → Res (List LVec)
  | [], [] => .ok []
  | formal :: formals, actual :: actuals => do
      let width ← match formal.type.width env with
        | .ok w => .ok w
        | .error msg => .unsupported s!"function formal '{formal.name}': {msg}"
      let value ← E.evalFunctionMemoryExpr env elems st ordinary actual
      let value := if formal.isSigned then value.resizeSigned width else value.resizeU width
      let rest ← E.evalFunctionArgs env elems st ordinary formals actuals
      .ok (value :: rest)
  | _ :: _, [] | [], _ :: _ => .unsupported "CallExpression:user-function:arity"

/-! Runtime execution for the retained function-body nodes.  These helpers
keep the source `PFnStmt` tree intact and use the ordinary four-state scalar
evaluator for each expression, so unknown actuals follow the same runtime
operator rules as the caller.  The subset is deliberately explicit. -/

inductive RuntimeFnFlow where
  | normal (locals : SvState)
  | returned (value : LVec)
  | breaked (locals : SvState)

def runtimeFnSubst (locals : SvState) : PExpr → PExpr
  | .ident name => match SvState.lookup locals name with
      | some value => .lit value
      | none => .ident name
  | .bitSel base index =>
      let base' := runtimeFnSubst locals base
      let index' := runtimeFnSubst locals index
      match base', index' with
      | .lit value, .lit iv =>
          match iv.toNat? with
          | some i => .lit (value.extract i 1)
          | none => .bitSel base' index'
      | _, _ => .bitSel base' index'
  | .partSel base msb lsb =>
      let base' := runtimeFnSubst locals base
      let msb' := runtimeFnSubst locals msb
      let lsb' := runtimeFnSubst locals lsb
      match base', msb', lsb' with
      | .lit value, .lit hi, .lit lo =>
          match hi.toNat?, lo.toNat? with
          | some h, some l => .lit (value.extract l (h - l + 1))
          | _, _ => .partSel base' msb' lsb'
      | _, _, _ => .partSel base' msb' lsb'
  | .functionCall name args => .functionCall name (args.map (runtimeFnSubst locals))
  | .unary op a => .unary op (runtimeFnSubst locals a)
  | .binary op a b => .binary op (runtimeFnSubst locals a) (runtimeFnSubst locals b)
  | .ternary c a b => .ternary (runtimeFnSubst locals c)
      (runtimeFnSubst locals a) (runtimeFnSubst locals b)
  | .concat xs => .concat (xs.map (runtimeFnSubst locals))
  | .resize w a => .resize w (runtimeFnSubst locals a)
  | .signedResize w a => .signedResize w (runtimeFnSubst locals a)
  | .squash2 w a => .squash2 w (runtimeFnSubst locals a)
  | .sysCall fn a => .sysCall fn (runtimeFnSubst locals a)
  | .repl n a => .repl (runtimeFnSubst locals n) (runtimeFnSubst locals a)
  | .reduce op a => .reduce op (runtimeFnSubst locals a)
  | .cast signed a => .cast signed (runtimeFnSubst locals a)
  | .arrayElem name is => .arrayElem name (is.map (runtimeFnSubst locals))
  | .arrayPart name is mode a b => .arrayPart name (is.map (runtimeFnSubst locals)) mode
      (runtimeFnSubst locals a) (runtimeFnSubst locals b)
  | e => e

def CoreMemDesign.evalRuntimeFnExpr (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (ctx : Option Nat) (e : PExpr) : Res LVec :=
  E.evalFunctionMemoryExpr env elems st
    (fun expr =>
      evalPure2 (locals ++ E.scalar.view st.scalar)
        (instExpr2 env elems ctx (runtimeFnSubst locals expr))) e

mutual

def CoreMemDesign.execRuntimeFnStmt (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → PFnStmt → Res RuntimeFnFlow
  | 0, _, _ => .unsupported "SubroutineSymbol:function-body:fuel"
  | fuel + 1, locals, .decl name ty _ two init _ => do
      let width ← match ty.width env with
        | .ok width => .ok width
        | .error msg => .unsupported s!"VariableDeclStatement:type: {msg}"
      let value ← match init with
        | none => .ok (if two then LVec.replicate width .l0 else LVec.xVec width)
        | some expr => E.evalRuntimeFnExpr env elems st locals (some width) expr
      .ok (.normal (SvState.set locals name (value.resizeU width)))
  | fuel + 1, locals, .assign target value =>
      match target with
      | .ident name =>
          match SvState.lookup locals name with
          | none => .unsupported s!"AssignmentExpression:function-local: '{name}' is not declared"
          | some old => do
              let v ← E.evalRuntimeFnExpr env elems st locals (some old.width) value
              .ok (.normal (SvState.set locals name (v.resizeU old.width)))
      | .bitSel name index =>
          match SvState.lookup locals name with
          | none => .unsupported s!"AssignmentExpression:function-local: '{name}' is not declared"
          | some old => do
              let iv ← E.evalRuntimeFnExpr env elems st locals none index
              let some position := iv.toNat?
                | .unsupported "AssignmentExpression:function-local-target: unknown bit index"
              let value ← E.evalRuntimeFnExpr env elems st locals (some 1) value
              if position < old.width then
                .ok (.normal (SvState.set locals name
                  (old.insertAt position (value.resizeU 1))))
              else
                .ok (.normal locals)
      | _ => .unsupported "AssignmentExpression:function-local-target"
  | fuel + 1, locals, .incDec name inc =>
      match SvState.lookup locals name with
      | none => .unsupported s!"AssignmentExpression:function-local: '{name}' is not declared"
      | some old =>
          let one := LVec.ofNat old.width 1
          let op := if inc then .m0 .add else .m0 .sub
          match evalMemBin op old one with
          | .ok value => .ok (.normal (SvState.set locals name value))
          | .timeout => .timeout
          | .unsupported msg => .unsupported msg
  | fuel + 1, locals, .ifStmt cond yes no => do
      let cv ← E.evalRuntimeFnExpr env elems st locals (some 1) cond
      if cv.condTrue then E.execRuntimeFnStmt env elems st fuel locals yes
      else match no with
        | some stmt => E.execRuntimeFnStmt env elems st fuel locals stmt
        | none => .ok (.normal locals)
  | fuel + 1, locals, .forLoop init cond step body => do
      match ← E.execRuntimeFnStmts env elems st fuel locals init with
      | .returned value => .ok (.returned value)
      | .breaked locals => .ok (.breaked locals)
      | .normal locals => E.execRuntimeFnLoop env elems st fuel locals cond step body
  | fuel + 1, locals, .caseStmt subject items default? => do
      let value ← E.evalRuntimeFnExpr env elems st locals none subject
      let patterns := items.flatMap (fun (patterns, _) => patterns)
      let patternValues ← patterns.mapM (E.evalRuntimeFnExpr env elems st locals none)
      let width := (value :: patternValues).foldl (fun current v => max current v.width) 0
      E.execRuntimeFnCase env elems st fuel locals (value.resizeU width) width items default?
  | fuel + 1, locals, .block body => E.execRuntimeFnStmts env elems st fuel locals body
  | fuel + 1, locals, .ret (some value) => do
      let v ← E.evalRuntimeFnExpr env elems st locals none value
      .ok (.returned v)
  | fuel + 1, locals, .ret none =>
      match SvState.lookup locals "" with
      | some value => .ok (.returned value)
      | none => .unsupported "ReturnStatement:value: bare return has no result binding"
  | fuel + 1, locals, .breakStmt => .ok (.breaked locals)
  | _, _, .unsupported kind text => .unsupported s!"{kind}: {text}"
termination_by fuel locals stmt => (fuel, sizeOf stmt)

def CoreMemDesign.execRuntimeFnCasePatterns (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → LVec → Nat →
    List PExpr → Res Bool
  | 0, _, _, _, _ => .unsupported "SubroutineSymbol:function-body:fuel"
  | _ + 1, _, _, _, [] => .ok false
  | fuel + 1, locals, subject, width, pattern :: rest => do
      let value ← E.evalRuntimeFnExpr env elems st locals (some width) pattern
      let matched ← evalMemBin .ceq subject value
      if matched.condTrue then .ok true
      else E.execRuntimeFnCasePatterns env elems st fuel locals subject width rest
termination_by fuel locals subject width patterns => (fuel, sizeOf patterns)

def CoreMemDesign.execRuntimeFnCase (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → LVec → Nat →
    List (List PExpr × PFnStmt) → Option PFnStmt → Res RuntimeFnFlow
  | 0, _, _, _, _, _ => .unsupported "SubroutineSymbol:function-body:fuel"
  | fuel + 1, locals, _, _, [], default? =>
      match default? with
      | some body => E.execRuntimeFnStmt env elems st fuel locals body
      | none => .ok (.normal locals)
  | fuel + 1, locals, subject, width, (patterns, body) :: rest, default? => do
      let matched ← E.execRuntimeFnCasePatterns env elems st fuel locals subject width patterns
      if matched then E.execRuntimeFnStmt env elems st fuel locals body
      else E.execRuntimeFnCase env elems st fuel locals subject width rest default?
termination_by fuel locals subject width items _ => (fuel, sizeOf items)

def CoreMemDesign.execRuntimeFnStmts (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → List PFnStmt → Res RuntimeFnFlow
  | 0, _, _ => .unsupported "SubroutineSymbol:function-body:fuel"
  | fuel + 1, locals, [] => .ok (.normal locals)
  | fuel + 1, locals, stmt :: rest => do
      match ← E.execRuntimeFnStmt env elems st fuel locals stmt with
      | .returned value => .ok (.returned value)
      | .breaked locals => .ok (.breaked locals)
      | .normal locals => E.execRuntimeFnStmts env elems st fuel locals rest
termination_by fuel stmts => (fuel, sizeOf stmts)

def CoreMemDesign.execRuntimeFnLoop (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → PExpr → List PFnStmt → PFnStmt → Res RuntimeFnFlow
  | 0, _, _, _, _ => .unsupported "SubroutineSymbol:function-body:fuel"
  | fuel + 1, locals, cond, step, body => do
      let cv ← E.evalRuntimeFnExpr env elems st locals (some 1) cond
      if !cv.condTrue then .ok (.normal locals)
      else match ← E.execRuntimeFnStmt env elems st fuel locals body with
        | .returned value => .ok (.returned value)
        | .breaked locals => .ok (.normal locals)
        | .normal locals =>
            match ← E.execRuntimeFnStmts env elems st fuel locals step with
            | .returned value => .ok (.returned value)
            | .breaked locals => .ok (.normal locals)
            | .normal locals => E.execRuntimeFnLoop env elems st fuel locals cond step body
termination_by fuel cond step body => (fuel, sizeOf cond + sizeOf step + sizeOf body)

end

mutual

def PExpr.hasFunctionNamed (name : String) : PExpr → Bool
  | .functionCall callee args => callee == name || PExpr.hasFunctionNamedList name args
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => PExpr.hasFunctionNamed name a
  | .binary _ a b => PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .ternary c a b => PExpr.hasFunctionNamed name c ||
      PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .concat xs => PExpr.hasFunctionNamedList name xs
  | .bitSel a b | .repl a b => PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .partSel a b c => PExpr.hasFunctionNamed name a ||
      PExpr.hasFunctionNamed name b || PExpr.hasFunctionNamed name c
  | .arrayElem _ xs => PExpr.hasFunctionNamedList name xs
  | .arrayPart _ xs _ a b => PExpr.hasFunctionNamedList name xs ||
      PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .lit _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .fill _ | .aggregateMember .. | .packageAggElem .. | .unsupported .. => false
termination_by structural e => e

def PExpr.hasFunctionNamedList (name : String) : List PExpr → Bool
  | [] => false
  | e :: es => PExpr.hasFunctionNamed name e || PExpr.hasFunctionNamedList name es
termination_by structural es => es

def PExpr.hasFunctionNamedOpt (name : String) : Option PExpr → Bool
  | none => false
  | some e => PExpr.hasFunctionNamed name e
termination_by structural opt => opt

def PFnStmt.hasFunctionNamed (name : String) : PFnStmt → Bool
  | .decl _ _ _ _ init _ => PExpr.hasFunctionNamedOpt name init
  | .assign _ value => PExpr.hasFunctionNamed name value
  | .incDec .. => false
  | .ifStmt cond yes no => PExpr.hasFunctionNamed name cond ||
      PFnStmt.hasFunctionNamed name yes || PFnStmt.hasFunctionNamedOpt name no
  | .caseStmt subject items default? => PExpr.hasFunctionNamed name subject ||
      PFnStmt.hasFunctionNamedCaseItems name items || PFnStmt.hasFunctionNamedOpt name default?
  | .forLoop init cond step body => PFnStmt.hasFunctionNamedList name init ||
      PExpr.hasFunctionNamed name cond || PFnStmt.hasFunctionNamedList name step ||
      PFnStmt.hasFunctionNamed name body
  | .block body => PFnStmt.hasFunctionNamedList name body
  | .ret value => PExpr.hasFunctionNamedOpt name value
  | .breakStmt => false
  | .unsupported .. => false
termination_by structural stmt => stmt

def PFnStmt.hasFunctionNamedList (name : String) : List PFnStmt → Bool
  | [] => false
  | stmt :: rest => PFnStmt.hasFunctionNamed name stmt || PFnStmt.hasFunctionNamedList name rest
termination_by structural rest => rest

def PFnStmt.hasFunctionNamedOpt (name : String) : Option PFnStmt → Bool
  | none => false
  | some stmt => PFnStmt.hasFunctionNamed name stmt
termination_by structural opt => opt

def PFnStmt.hasFunctionNamedCaseItems (name : String) : List (List PExpr × PFnStmt) → Bool
  | [] => false
  | (patterns, body) :: rest =>
      PExpr.hasFunctionNamedList name patterns || PFnStmt.hasFunctionNamed name body ||
        PFnStmt.hasFunctionNamedCaseItems name rest
termination_by structural rest => rest

end

/-! A source-shaped function call keeps the parser's `PExpr.functionCall`
node.  IEEE 1800-2023 §§13.4–13.5 define the automatic function's input
formal binding, expression evaluation, and return conversion; the evaluator
implements that direct call here rather than replacing the node with an
inlined expression.  Static functions and output/ref/inout formals remain
named refusals because their storage and side effects are outside this
source-shaped expression subset. -/
def CoreMemDesign.evalFunction (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) (name : String) (args : List PExpr) : Res LVec :=
  match env.functions.find? (fun f => f.name == name) with
  | none => .unsupported s!"CallExpression:user-function: function '{name}' is not declared"
  | some f =>
      if !f.automatic then
        .unsupported s!"SubroutineSymbol:static: function '{name}' is not automatic"
      else if f.formals.any (fun formal => !formal.isInput) then
        .unsupported s!"SubroutineSymbol:formal: function '{name}' formals must be input-only"
      else if (f.body.map (PExpr.hasFunctionNamed f.name) |>.getD false) ||
          (f.stmts.map (PFnStmt.hasFunctionNamedList f.name)).getD false then
        .unsupported s!"SubroutineSymbol:recursive: function '{name}' calls itself"
      else
        match f.returnType.width env with
        | .error msg => .unsupported s!"SubroutineSymbol:return-type: {msg}"
        | .ok returnWidth => do
            /- Formal signedness is part of the function's source scope.  Keep
            it in the same environment used for every body expression, so a
            signed formal remains signed when it is used as a memory index
            (and in any nested expression), rather than only when its value is
            initially resized. -/
            let functionEnv :=
              { env with declSigned :=
                  (f.formals.map (fun formal => (formal.name, formal.isSigned))) ++ env.declSigned }
            let values ← E.evalFunctionArgs env elems st
              (fun expr => E.evalScalarLocals env elems st none locals expr) f.formals args
            match f.stmts with
            | some stmts =>
                let bindings := f.formals.zip values |>.map fun (formal, value) =>
                  (formal.name, value)
                let resultInit := if f.returnTwoState then
                  LVec.replicate returnWidth .l0 else LVec.xVec returnWidth
                let locals0 := SvState.set bindings f.name resultInit
                match ← E.execRuntimeFnStmts functionEnv elems st 65536 locals0 stmts with
                | .returned value => .ok (if f.isSigned then value.resizeSigned returnWidth else value.resizeU returnWidth)
                | .normal locals =>
                    match SvState.lookup locals f.name with
                    | some value => .ok (if f.isSigned then value.resizeSigned returnWidth else value.resizeU returnWidth)
                    | none => .unsupported s!"SubroutineSymbol:return: function '{name}' has no result variable"
                | .breaked _ => .unsupported "BreakStatement: outside loop"
            | none =>
                match f.body with
                | none => .unsupported s!"SubroutineSymbol:body: function '{name}' has no expression body"
                | some body =>
                    let bindings := f.formals.zip values |>.map fun (formal, value) => (formal.name, value)
                    let value ← E.evalFunctionMemoryExpr functionEnv elems st
                      (fun expr => E.evalScalarLocals functionEnv elems st (some returnWidth) bindings expr) body
                    .ok (if f.isSigned then value.resizeSigned returnWidth else value.resizeU returnWidth)

/-! `$test$plusargs` takes a source string pattern.  String literals are
    represented by the parser as known packed vectors, with the first source
    character in the most-significant byte. -/

def coreMemStringLiteral? : PExpr → Option String
  | .lit value =>
      if value.width == 0 || value.width % 8 != 0 || !value.allKnown then none
      else
        let bytes := value.width / 8
        some (String.ofList ((List.range bytes).reverse.map fun index =>
          Char.ofNat ((value.toNat / (2 ^ (8 * index))) % 256)))
  | _ => none

def CoreMemDesign.evalSysCall (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (fn : SysFn) (arg : PExpr) : Res LVec :=
  match fn with
  | .testPlusargs =>
      match coreMemStringLiteral? arg with
      | some pattern =>
          .ok (LVec.ofLogic (if Plusargs.test E.plusargs pattern then .l1 else .l0))
      | none => .unsupported
          "SysCall:$test$plusargs: argument must be a known string literal"
  | _ => E.evalScalarLocals env elems st none locals (.sysCall fn arg)

/-! The source-shaped size-cast operand type is shared by the evaluator and
the clocked read-set walker. Declared unpacked-memory element types take
priority over the generic constant-signedness fallback. -/
def CoreMemDesign.sizeCastOperandType? (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (operand : PExpr) : Option (Nat × Bool) :=
  let declType? := match operand with
    | .ident n =>
        match E.scalar.resolve n with
        | some x => (E.scalar.declOf x).map fun (d : Decl) => (Decl.width d, d.isSigned)
        | none => none
    | .paramRef n (some pkg) =>
        match env.packageFVal pkg n with
        | some t => some (t.2.1, t.2.2)
        | none => (env.packageNVal pkg n).map (fun t : Int × Nat × Bool => (t.2.1, t.2.2))
    | _ => none
  let memoryType? := match operand with
    | .arrayElem name _ =>
        E.memDecl? name |>.map fun md => (md.shape.elemWidth, md.shape.signed)
    | _ => none
  match operand with
  | .bitSel _ _ => some (1, false)
  | _ =>
      match memoryType? with
      | some t => some t
      | none =>
          match operand.constSigned? env with
          | some signed =>
              match declType? with
              | some (w, _) => some (w, signed)
              | none => some (32, signed)
          | none =>
              match declType? with
              | some t => some t
              | none =>
                  (selfWidth2 env elems operand).map fun width =>
                    (width, operand.constSigned? env |>.getD false)

def CoreMemDesign.netArrayElemWidth? (E : CoreMemDesign) (name : String) : Option Nat :=
  let pfx := s!"{name}["
  (E.scalar.decls.toList.find? (fun dc => dc.isNet && dc.name.startsWith pfx)).map Decl.width

def CoreMemDesign.evalNetArrayElemV (E : CoreMemDesign) (view : SvState)
    (name : String) (iv : LVec) : Res LVec :=
  match iv.toInt? with
  | some k =>
      let element := s!"{name}[{k}]"
      match E.scalar.resolve element with
      | some x =>
          match E.scalar.declOf x with
          | some dc =>
              if dc.isNet then
                .ok ((SvState.lookup view element).getD (LVec.replicate dc.width .lz))
              else .unsupported
                s!"ArraySel: unpacked net array '{name}' element '{element}' is not a net"
          | none => .unsupported
              s!"ArraySel: unpacked net array '{name}' element '{element}' has no declaration"
      | none =>
          match E.netArrayElemWidth? name with
          | some width => .ok (LVec.xVec width)
          | none => .unsupported
              s!"ArraySel: unpacked net array '{name}' has no element '{element}'"
  | none =>
      match E.netArrayElemWidth? name with
      | some width => .ok (LVec.xVec width)
      | none => .unsupported
          s!"ArraySel: unpacked net array '{name}' has unknown element geometry"

mutual

def CoreMemDesign.evalIndexLocals (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) (e : PExpr) : Res LVec :=
  match evalInt env e with
  | .ok i => .ok (LVec.ofInt 32 i)
  | .error _ => E.evalExprLocals env elems st none locals e
termination_by 2 * sizeOf e + 1

def CoreMemDesign.evalIndexLocalsList (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : List PExpr → Res (List LVec)
  | [] => .ok []
  | e :: es => do
      let x ← E.evalIndexLocals env elems st locals e
      let xs ← E.evalIndexLocalsList env elems st locals es
      .ok (x :: xs)
termination_by es => 2 * sizeOf es + 1

def CoreMemDesign.evalAggPath (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) :
    List (Option String × Option PExpr) → Res AggPath
  | [] => .ok []
  | (some field, none) :: rest => do
      let tail ← E.evalAggPath env elems st locals rest
      .ok (.field field :: tail)
  | (none, some index) :: rest => do
      let iv ← E.evalIndexLocals env elems st locals index
      let some value := if PExpr.indexSigned env index then iv.toInt? else iv.toNat?.map Int.ofNat
        | .unsupported "MemberAccessExpression:aggregate: unknown index"
      let tail ← E.evalAggPath env elems st locals rest
      .ok (.index value :: tail)
  | _ :: _ => .unsupported "MemberAccessExpression:aggregate: malformed path"
termination_by path => 2 * sizeOf path

def CoreMemDesign.evalAggregateMember (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (base : String) (path : List (Option String × Option PExpr)) : Res LVec := do
  let some decl := E.aggregateDecl? base
    | .unsupported s!"MemberAccessExpression:aggregate: declaration '{base}' is not present"
  let steps ← E.evalAggPath env elems st locals path
  let some value := st.aggregates.read? decl.id steps
    | .unsupported s!"MemberAccessExpression:aggregate: path in '{base}' is invalid"
  .ok value.bits
termination_by 2 * sizeOf path + 1

def CoreMemDesign.evalExprLocals (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (ctx : Option Nat) (locals : SvState) : PExpr → Res LVec
  | e@(.arrayElem name [index]) => do
      match E.memDecl? name with
      | some md =>
          let idx ← E.evalIndexLocals env elems st locals index
          match st.memory.readIndexId md.shape.id (PExpr.indexSigned env index) idx with
          | some v => .ok v
          | none => .unsupported s!"ArraySel: memory identity for '{name}' is not present"
      | none => do
          if E.netArrayElemWidth? name |>.isSome then
            let iv ← E.evalIndexLocals env elems st locals index
            E.evalNetArrayElemV (locals ++ E.scalar.view st.scalar) name iv
          else E.evalScalarLocals env elems st ctx locals e
  | e@(.arrayElem name indices) => do
      match E.memDecl? name with
      | some md =>
          let idxs ← E.evalIndexLocalsList env elems st locals indices
          let signs := indices.map (PExpr.indexSigned env)
          match st.memory.readPathId md.shape.id signs idxs with
          | some v => .ok v
          | none => .unsupported s!"ArraySel: memory identity for '{name}' is not present"
      | none => E.evalScalarLocals env elems st ctx locals e
  | e@(.arrayPart name _ _ _ _) =>
      match E.memDecl? name with
      | some _ =>
          .unsupported s!"ArraySel:part: memory '{name}' part select is outside this E slice"
      | none => E.evalScalarLocals env elems st ctx locals e
  | .aggregateMember base path => E.evalAggregateMember env elems st locals base path
  | e@(.bitSel base index) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then do
        let bv ← E.evalExprLocals env elems st none locals base
        let iv ← E.evalIndexLocals env elems st locals index
        let position? := if index.signedCast then iv.toInt?
          else iv.toNat?.map Int.ofNat
        match position? with
        | some position =>
            if 0 ≤ position && position < bv.width then
              .ok (bv.extract position.toNat 1)
            else .ok (LVec.xVec 1)
        | none => .ok (LVec.xVec 1)
      else E.evalScalarLocals env elems st ctx locals e
  | .functionCall name [widthExpr, operand] =>
      if name == sizeCastName then
        let widthResult : Except String Int := match widthExpr with
          | .int width => .ok width
          | _ => evalConstInt env widthExpr
        match widthResult with
        | .ok width =>
            let operandType? := E.sizeCastOperandType? env elems operand
            match operandType? with
            | some (operandWidth, signed) => do
                let value ← E.evalExprLocals env elems st (some operandWidth) locals operand
                .ok (if signed then value.resizeSigned width.toNat else value.resizeU width.toNat)
            | none => .unsupported "ConversionExpression:width"
        | .error message => .unsupported s!"ConversionExpression:width: {message}"
      else E.evalFunction env elems st locals name [widthExpr, operand]
  | .functionCall name args => E.evalFunction env elems st locals name args
  | e@(.unary op a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then do
        evalMemUnary op (← E.evalExprLocals env elems st ctx locals a)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.binary op a b) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then do
        evalMemBin op (← E.evalExprLocals env elems st ctx locals a)
          (← E.evalExprLocals env elems st ctx locals b)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.ternary c a b) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then
        do
          let cv ← E.evalExprLocals env elems st none locals c
          let tv ← E.evalExprLocals env elems st ctx locals a
          let fv ← E.evalExprLocals env elems st ctx locals b
          .ok (LVec.ternary cv tv fv)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.concat xs) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then do
        let vs ← E.evalMemExprListLocals env elems st locals xs
        .ok (LVec.concatMany vs.toArray)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.resize _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then do
        let v ← E.evalExprLocals env elems st ctx locals a
        .ok (v.resizeU (ctx.getD v.width))
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.signedResize _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then do
        let v ← E.evalExprLocals env elems st ctx locals a
        .ok (v.resizeSigned (ctx.getD v.width))
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.squash2 _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then do
        return (← E.evalExprLocals env elems st ctx locals a).toTwoState
      else E.evalScalarLocals env elems st ctx locals e
  | e => E.evalScalarLocals env elems st ctx locals e
termination_by e => 2 * sizeOf e

def CoreMemDesign.evalMemExprListLocals (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : List PExpr → Res (List LVec)
  | [] => .ok []
  | e :: es => do
      let v ← E.evalExprLocals env elems st none locals e
      let vs ← E.evalMemExprListLocals env elems st locals es
      .ok (v :: vs)
termination_by es => 2 * sizeOf es

end

def CoreMemDesign.evalIndex (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (e : PExpr) : Res LVec :=
  E.evalIndexLocals env elems st [] e

def CoreMemDesign.evalExpr (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (ctx : Option Nat) (e : PExpr) : Res LVec :=
  E.evalExprLocals env elems st ctx [] e

/-! IEEE 1800-2023 §§11.6.1 and 11.8.2. The runtime and cached paths
use the same signed operand sizing. Native memory reads need the runtime
state, so pass the assignment context through their source evaluator. -/
def CoreMemDesign.evalAssignExprLocals (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (ctx : Option Nat)
    (locals : SvState) (e : PExpr) : Res LVec :=
  if signedArithmeticWidening env elems ctx e then
    if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then
      E.evalExprLocals env elems st ctx locals e
    else
      evalPure2 (locals ++ E.scalar.view st.scalar) (instSignedArithmetic2 env elems ctx e)
  else match ctx, selfWidth2 env elems e with
  | some tw, some sw =>
      if sw == tw then
        E.evalExprLocals env elems st (some sw) locals e
      else if sw < tw then
        match e, e.assignmentSigned? env with
        | .squash2 _ operand, some true => do
            let source := match operand with
              | .resize _ inner => inner
              | .signedResize _ inner => inner
              | inner => inner
            let ow := selfWidth2 env elems source
            let value ← E.evalExprLocals env elems st ow locals source
            .ok (value.resizeSigned tw).toTwoState
        | _, some true => do
            let value ← E.evalExprLocals env elems st (some sw) locals e
            .ok (value.resizeSigned tw)
        | _, _ => E.evalExprLocals env elems st (some tw) locals e
      else
        E.evalExprLocals env elems st (some tw) locals e
  | _, _ => E.evalExprLocals env elems st ctx locals e

def CoreMemDesign.evalCombAssignExprLocals (E : CoreMemDesign) (assignmentCtx : Bool)
    (env : IEnv) (elems : List (String × Nat)) (st : CoreMemState) (ctx : Option Nat)
    (locals : SvState) (e : PExpr) : Res LVec :=
  if assignmentCtx then E.evalAssignExprLocals env elems st ctx locals e
  else E.evalExprLocals env elems st ctx locals e

mutual
def LeanModels.Sv.PExpr.hasTestPlusargs : PExpr → Bool
  | .sysCall .testPlusargs _ => true
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => LeanModels.Sv.PExpr.hasTestPlusargs a
  | .binary _ a b => LeanModels.Sv.PExpr.hasTestPlusargs a || LeanModels.Sv.PExpr.hasTestPlusargs b
  | .ternary c a b => LeanModels.Sv.PExpr.hasTestPlusargs c ||
      LeanModels.Sv.PExpr.hasTestPlusargs a || LeanModels.Sv.PExpr.hasTestPlusargs b
  | .concat xs => LeanModels.Sv.PExpr.hasTestPlusargsList xs
  | .bitSel a b | .repl a b => LeanModels.Sv.PExpr.hasTestPlusargs a ||
      LeanModels.Sv.PExpr.hasTestPlusargs b
  | .partSel a b c => LeanModels.Sv.PExpr.hasTestPlusargs a ||
      LeanModels.Sv.PExpr.hasTestPlusargs b || LeanModels.Sv.PExpr.hasTestPlusargs c
  | .arrayElem _ xs => LeanModels.Sv.PExpr.hasTestPlusargsList xs
  | .arrayPart _ xs _ a b => LeanModels.Sv.PExpr.hasTestPlusargsList xs ||
      LeanModels.Sv.PExpr.hasTestPlusargs a || LeanModels.Sv.PExpr.hasTestPlusargs b
  | .functionCall _ xs => LeanModels.Sv.PExpr.hasTestPlusargsList xs
  | _ => false

def LeanModels.Sv.PExpr.hasTestPlusargsList : List PExpr → Bool
  | [] => false
  | x :: xs => LeanModels.Sv.PExpr.hasTestPlusargs x ||
      LeanModels.Sv.PExpr.hasTestPlusargsList xs
end

def CoreMemDesign.evalRuntimeExpr (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (ctx : Option Nat)
    (e : PExpr) : Res LVec :=
  match e with
  | .sysCall fn arg => E.evalSysCall env elems st [] fn arg
  | .ternary c a b => do
      let cv ← E.evalRuntimeExpr env elems st none c
      let tv ← if LeanModels.Sv.PExpr.hasTestPlusargs a then E.evalRuntimeExpr env elems st ctx a
        else E.evalExprLocals env elems st ctx [] a
      let fv ← if LeanModels.Sv.PExpr.hasTestPlusargs b then E.evalRuntimeExpr env elems st ctx b
        else E.evalExprLocals env elems st ctx [] b
      .ok (LVec.ternary cv tv fv)
  | _ => E.evalExprLocals env elems st ctx [] e

/-! Function calls can occur below an ordinary expression operator.  Keep the
source expression tree and recursively evaluate those children with the same
call operation, instead of sending the whole tree through `instExpr2`, whose
function-call refusal is still the correct boundary for the clocked scalar
profiles. -/
mutual

def CoreMemDesign.evalFunctionExprList (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (ctx : Option Nat)
    (call : String → List PExpr → Res LVec) : List PExpr → Res (List LVec)
  | [] => .ok []
  | e :: rest => do
      let value ← E.evalFunctionExpr env elems st ctx call e
      let values ← E.evalFunctionExprList env elems st ctx call rest
      .ok (value :: values)

def CoreMemDesign.evalFunctionExpr (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (ctx : Option Nat)
    (call : String → List PExpr → Res LVec) : PExpr → Res LVec
  | .functionCall name args => call name args
  | .unary op arg => do
      let value ← E.evalFunctionExpr env elems st ctx call arg
      evalMemUnary op value
  | .binary op left right => do
      let l ← E.evalFunctionExpr env elems st ctx call left
      let r ← E.evalFunctionExpr env elems st ctx call right
      evalMemBin op l r
  | .ternary cond thenE elseE => do
      let c ← E.evalFunctionExpr env elems st none call cond
      let t ← E.evalFunctionExpr env elems st ctx call thenE
      let f ← E.evalFunctionExpr env elems st ctx call elseE
      .ok (LVec.ternary c t f)
  | .concat parts => do
      let values ← E.evalFunctionExprList env elems st ctx call parts
      .ok (LVec.concatMany values.toArray)
  | .resize width arg => do
      let value ← E.evalFunctionExpr env elems st ctx call arg
      .ok (value.resizeU width)
  | .signedResize width arg => do
      let value ← E.evalFunctionExpr env elems st ctx call arg
      .ok (value.resizeSigned width)
  | .squash2 _ arg => do
      let value ← E.evalFunctionExpr env elems st ctx call arg
      .ok value.toTwoState
  | e => E.evalExprLocals env elems st ctx [] e

end


/-! A continuous scalar assignment has no local bindings.  Once the source
expression has no native-memory read, its `Expr2` lowering is independent of
the state and can be reused from `CoreMemDesign.compiledAssigns`; a memory
read must stay on `evalExpr`, whose source-shaped evaluator threads
`MemState`. -/
def CoreMemDesign.evalScalarAssignAtViewAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (ctx : Option Nat) (index : Nat) (value : PExpr) : Res LVec :=
  if LeanModels.Sv.PExpr.hasUserFunctionCall value then
    -- User functions retain their parser node and need the source-shaped
    -- evaluator's formal binding and return conversion (§§13.4–13.5).
    E.evalFunctionExpr env elems st ctx
      (fun name args => E.evalFunction env elems st [] name args) value
  else if LeanModels.Sv.PExpr.hasTestPlusargs value then
    -- Calls, including `$test$plusargs`, depend on the explicit runtime
    -- environment carried by `CoreMemDesign`.  Keep the parser-shaped
    -- expression on the source evaluator instead of asking `Expr2` to
    -- manufacture a declared-signal value for an external query.
    E.evalRuntimeExpr env elems st ctx value
  else if LeanModels.Sv.PExpr.hasSizeCast value then
    E.evalAssignExprLocals env elems st ctx [] value
  else if LeanModels.Sv.PExpr.hasMemoryRead value || coreMemHasFlatCellRead E value ||
            LeanModels.Sv.PExpr.hasAggregateMember value then
    E.evalAssignExprLocals env elems st ctx [] value
  else
    match E.compiledAssigns[index]? with
    | some (some compiled) => evalPure2 view compiled
    | _ => E.evalAssignExprLocals env elems st ctx [] value

def CoreMemDesign.evalScalarAssignAtView (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (ctx : Option Nat) (index : Nat) (value : PExpr) : Res LVec :=
  if LeanModels.Sv.PExpr.hasUserFunctionCall value then
    E.evalFunctionExpr env elems st ctx
      (fun name args => E.evalFunction env elems st [] name args) value
  else if LeanModels.Sv.PExpr.hasTestPlusargs value then
    E.evalRuntimeExpr env elems st ctx value
  else if LeanModels.Sv.PExpr.hasSizeCast value then
    E.evalExpr env elems st ctx value
  else if LeanModels.Sv.PExpr.hasMemoryRead value || coreMemHasFlatCellRead E value ||
            LeanModels.Sv.PExpr.hasAggregateMember value then
    E.evalExpr env elems st ctx value
  else
    match E.compiledAssigns[index]? with
    | some (some compiled) => evalPure2 view compiled
    | _ => E.evalExpr env elems st ctx value

def CoreMemDesign.evalScalarAssignAt (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (ctx : Option Nat)
    (index : Nat) (value : PExpr) : Res LVec :=
  E.evalScalarAssignAtView env elems st (E.scalar.view st.scalar) ctx index value

def evalMemExprList (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) : List PExpr → Res (List LVec)
  | [] => .ok []
  | e :: es => do
      let v ← E.evalExpr env elems st none e
      let vs ← evalMemExprList E env elems st es
      .ok (v :: vs)

/-! ## Source-shaped case selection

Case selection stays on the retained `PStmt.caseStmt` node.  Patterns are
evaluated in the current state, compared with the parser's IEEE case matcher,
and the first matching arm is returned without rewriting the arm into an
`if` chain.  Qualified-case claims inspect every arm before the selected arm
runs; `casez`/`casex` use the same parser-native wildcard matcher. -/

def coreMemCaseHits (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (subject : LVec) (mode : CaseMode) :
    List (List PExpr × PStmt) → Res Nat
  | [] => .ok 0
  | (patterns, _) :: rest => do
      let values ← evalMemExprList E env elems st patterns
      let n ← coreMemCaseHits E env elems st subject mode rest
      .ok (if values.any (fun value => caseHit mode subject value) then n + 1 else n)

def coreMemSelectCase (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (subject : LVec) (mode : CaseMode) :
    List (List PExpr × PStmt) → Option PStmt → Res (Option PStmt)
  | [], default? => .ok default?
  | (patterns, body) :: rest, default? => do
      let values ← evalMemExprList E env elems st patterns
      if values.any (fun value => caseHit mode subject value) then
        .ok (some body)
      else
        coreMemSelectCase E env elems st subject mode rest default?

/-! ## Source-shaped edge bodies -/

/- An edge activation carries both the state changed immediately by blocking
assignments and the updates deferred to the NBA region.  Keeping the state in
the result is what makes source order observable: a later statement samples a
value written by an earlier blocking assignment, while an NBA still samples
the state at its issue site. -/
structure CoreMemExecResult where
  state : CoreMemState
  scalarQ : NbaQueue2
  memoryQ : MemNbaQueue
  /-- Automatic procedural locals live only for this source activation. -/
  locals : SvState := []

abbrev CoreMemExec := Res CoreMemExecResult

abbrev CoreMemQueue := NbaQueue2 × MemNbaQueue

def CoreMemDesign.scalarTarget (E : CoreMemDesign) (name : String) : Option Nat :=
  E.scalarWidth? name

/-! A fixed-size unpacked net which has been expanded by generate elaboration is
retained as one scalar declaration per element (`a[0]`, `a[1]`, ...), while the
continuous assignment node keeps its source-shaped `ArraySel` target.  Such an
element has ordinary net semantics and must use the scalar driver path.  Keep
this conversion generic and require the retained declaration to say that the
element is a net, so packed-array selects continue through `instLhs2`. -/
@[simp] def CoreMemDesign.netArrayElemIdent? (E : CoreMemDesign) (env : IEnv)
    (name : String) (indices : List PExpr) : Option String :=
  match indices with
  | [index] =>
      match evalInt env index with
      | .ok k =>
          let element := s!"{name}[{k}]"
          match E.scalar.resolve element with
          | some x =>
              match E.scalar.declOf x with
              | some dc => if dc.isNet then some element else none
              | none => none
          | none => none
      | .error _ => none
  | _ => none

@[simp] def CoreMemDesign.netArrayElemTarget? (E : CoreMemDesign) (env : IEnv) :
    PLhs → PLhs
  | .arrayElem name indices =>
      match E.memDecl? name with
      | some _ => .arrayElem name indices
      | none =>
          match E.netArrayElemIdent? env name indices with
          | some element => .ident element
          | none => .arrayElem name indices
  | target => target

/-! A parser-native select target can name either a retained unpacked memory or
 a packed scalar declaration.  The former stays on `MemState`; the latter is
 lowered to the existing `Lhs2` window resolver used by E's scalar semantics.
This distinction is required for source-shaped edge bodies such as
`decoded_rs1[regindex_bits-1] <= 1` beside `cpuregs[latched_rd] <= ...`.
The source `PLhs` node remains the authority; `instLhs2` is only the existing
window interpretation of that node (IEEE 1800-2023 §11.5.1). -/
def CoreMemDesign.scalarLhs2 (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (target : PLhs) : Res (Lhs2 × Nat) :=
  match instLhs2 env elems target with
  | .ok result => .ok result
  | .error msg => .unsupported s!"11.5.1: scalar select target: {msg}"

def scalarNbaWindows (value : LVec) : List (String × Nat × Nat) → NbaQueue2
  | windows =>
      let total := windows.foldl (fun n (_, _, width) => n + width) 0
      let replacement := value.resizeU total
      let rec go (remaining : List (String × Nat × Nat))
          (remainingWidth : Nat) : NbaQueue2 :=
        match remaining with
        | [] => []
        | (name, lo, width) :: rest =>
            let nextWidth := remainingWidth - width
            (name, lo, replacement.extract nextWidth width) ::
              go rest nextWidth
      go windows total

def CoreMemDesign.writeScalarLhs2 (E : CoreMemDesign) (st : CoreMemState)
    (lhs : Lhs2) (value : LVec) : Res CoreMemState :=
  let view := E.scalar.view st.scalar
  match lhs with
  | .concat _ => do
      let windows ← resolveConcatLhs2 4096 view lhs
      let view' ← writeConcatLhs2 view value windows
      .ok (E.compactScalar st view')
  | _ => do
      let (name, window) ← resolveLhs2 4096 view lhs
      match window with
      | none => .ok st
      | some (lo, width) =>
          match E.scalar.resolve name with
          | none => .unsupported s!"11.5.1: scalar select target '{name}' is undeclared"
          | some x =>
              let old := st.scalar x
              .ok (E.setScalarState st name
                (old.bits.insertAt lo (value.resizeU width)))

def CoreMemDesign.execScalarTarget (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (target : PLhs)
    (value : PExpr) : Res CoreMemState := do
  let (lhs, width) ← E.scalarLhs2 env elems target
  let v ← E.evalExpr env elems st (some width) value
  E.writeScalarLhs2 st lhs v

def CoreMemDesign.issueScalarTarget (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (target : PLhs)
    (value : LVec) : Res CoreMemQueue := do
  let (lhs, _) ← E.scalarLhs2 env elems target
  let view := E.scalar.view st.scalar
  let windows ← resolveConcatLhs2 4096 view lhs
  .ok (scalarNbaWindows value windows, [])

def CoreMemDesign.issueTarget (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (target : PLhs) (value : LVec) : Res CoreMemQueue :=
  match target with
  | .ident name =>
      match E.scalarTarget name with
      | some _ => .ok ([(name, 0, value)], [])
      | none => .unsupported s!"11.5.1: scalar NBA target '{name}' is undeclared"
  | .arrayElem name indices =>
      match E.memDecl? name with
      | none => E.issueScalarTarget env elems st (.arrayElem name indices) value
      | some md =>
          match indices with
          | [index] =>
              let idx := E.evalIndex env elems st index
              match idx with
              | .timeout => .timeout
              | .unsupported m => .unsupported m
              | .ok iv =>
                  match st.memory.issueNba md.shape.id (PExpr.indexSigned env index) iv value with
                  | .missing => .unsupported s!"11.5.1: memory identity for '{name}' is not present"
                  | .noOp => .ok ([], [])
                  | .queued u => .ok ([], [u])
          | _ => do
              let idxs ← indices.mapM (E.evalIndex env elems st)
              let signs := indices.map (PExpr.indexSigned env)
              match st.memory.issuePathNba md.shape.id signs idxs value with
              | .missing => .unsupported s!"11.5.1: memory identity for '{name}' is not present"
              | .noOp => .ok ([], [])
              | .queued u => .ok ([], [u])
  | target => E.issueScalarTarget env elems st target value

def CoreMemDesign.writeMemoryAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (target : PLhs)
    (md : CoreMemDecl) (value : LVec) : Res CoreMemState :=
  match target with
  | .arrayElem name indices =>
      do
        let idxs ← indices.mapM (E.evalIndex env elems st)
        let signs := indices.map (PExpr.indexSigned env)
        match st.memory.writePathId md.shape.id signs idxs value with
        | some memory => .ok { st with memory }
        | none => .unsupported s!"11.5.1: memory identity for '{name}' is not present"
  | _ =>
      match LeanModels.Sv.MemState.writeTarget env md.source target value st.memory with
      | .error msg => .unsupported msg
      | .ok none => .unsupported "10.3: continuous target is not one-rank"
      | .ok (some memory) => .ok { st with memory }

/-! `writeScalarBitAssign` is the continuous select-target write as it was before 2026-12-01,
kept unchanged under its own name.  It writes the right-hand side, evaluated at context width 1,
at bit `position` and bounds-checks `position < width` of the WHOLE vector: the meaning of a
bit-select of a one-dimensional vector, and wrong for an element of a multi-dimensional packed
array, whose window starts `position * ew` bits up and is `ew` bits wide (IEEE 1800-2023 §7.4.5):
`assign o_y[0] = i_a[0]; assign o_y[1] = i_a[1];` on `logic [1:0][2:0]` settled to `xx1011` for
`i_a = 101011`.  `settleAssignAt` no longer calls it (its `BitSel` and scalar one-index `ArraySel`
arms call `execScalarTarget`); the retained `settleAssignAtBeforeArrayBitSel` and
`settleAssignAtV0` do, so they keep their previous meaning. -/
def CoreMemDesign.writeScalarBitAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String)
    (index : PExpr) (value : PExpr) : Res CoreMemState := do
  let width ← match E.scalarWidth? name with
    | some w => .ok w
    | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
  let iv ← E.evalIndex env elems st index
  let vv ← E.evalExpr env elems st (some 1) value
  let current ← match E.scalar.resolve name with
    | some x => .ok (st.scalar x)
    | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
  let position? := if index.signedCast then iv.toInt?
    else iv.toNat?.map Int.ofNat
  match position? with
  | some position =>
      if 0 ≤ position && position < width then
        .ok (E.setScalarState st name (current.bits.insertAt position.toNat vv))
      else .ok st
  | none => .ok st

/-! A packed part-select target is the source-shaped port-connection form
used by a parameterized child (`y[W/2-1:0]`).  Bounds are constants after
the parent point is instantiated; preserve the target window with the same
LSB-first `LVec.insertAt` primitive used by scalar bit writes. -/
def CoreMemDesign.writeScalarPartAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String)
    (msb lsb : PExpr) (value : LVec) : Res CoreMemState := do
  let width ← match E.scalarWidth? name with
    | some w => .ok w
    | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
  let hi ← E.evalIndex env elems st msb
  let lo ← E.evalIndex env elems st lsb
  let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
  let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
  if hi < lo then
    .unsupported "10.3: packed part-select has descending runtime bounds"
  else if hi >= width then
    .unsupported "10.3: packed part-select upper bound is outside the scalar target"
  else
    match E.scalar.resolve name with
    | some x =>
        let old := st.scalar x
        let w := hi - lo + 1
        .ok (E.setScalarState st name (old.bits.insertAt lo (value.resizeU w)))
    | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"

/-- The pre-select evaluator for a scalar packed part-select.  It remains a
reference for the conservativity lemmas while the live evaluator uses
`scalarLhs2` for every select spelling. -/
def CoreMemDesign.execScalarArrayPartV0 (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (index : Nat) (target : PLhs) (value : PExpr) : Res CoreMemState :=
  match target with
  | .arrayPart name [] .range msb lsb => do
      let width ← match E.scalarWidth? name with
        | some w => .ok w
        | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
      let hi ← E.evalIndex env elems st msb
      let lo ← E.evalIndex env elems st lsb
      let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
      let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
      if hi < lo || hi >= width then
        .unsupported "10.3: packed part-select bounds are outside the scalar target"
      else
        let w := hi - lo + 1
        let v ← E.evalScalarAssignAtView env elems st view (some w) index value
        E.writeScalarPartAssign env elems st name msb lsb v
  | .arrayPart name [] mode base widthExpr => do
      let width ← match E.scalarWidth? name with
        | some w => .ok w
        | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
      let bv ← E.evalIndex env elems st base
      let wv ← E.evalIndex env elems st widthExpr
      let some b := bv.toNat? | .unsupported "10.3: indexed part-select base is unknown"
      let some w := wv.toNat? | .unsupported "10.3: indexed part-select width is unknown"
      if w == 0 then
        .unsupported "10.3: indexed part-select has zero width"
      else
        let bounds := match mode with
          | .up => if b + w - 1 < width then some (b, b + w - 1) else none
          | .down => if b + 1 >= w && b < width then some (b - w + 1, b) else none
          | .range => none
        match bounds with
        | none => .unsupported "10.3: indexed part-select bounds are outside the scalar target"
        | some (lo, _) =>
            let v ← E.evalScalarAssignAtView env elems st view (some w) index value
            match E.scalar.resolve name with
            | some x =>
                let old := st.scalar x
                .ok (E.setScalarState st name
                  (old.bits.insertAt lo (v.resizeU w)))
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
  | _ => .unsupported "10.3: expected scalar packed part-select target"

/-! A whole unpacked-array port connection remains a source-shaped array
assignment.  Its runtime meaning is the ordinary continuous assignment of
each element to the child declaration; `MemState.copyId` performs that copy
without expanding the declaration into cells. -/
def CoreMemDesign.copyMemoryAssign (E : CoreMemDesign) (st : CoreMemState)
    (target source : String) : Res CoreMemState :=
  match E.memDecl? target, E.memDecl? source with
  | some dst, some src =>
      match st.memory.copyId src.shape.id dst.shape.id with
      | some memory => .ok { st with memory }
      | none => .unsupported
          s!"23.3.3: unpacked port connection '{source}' to '{target}' has incompatible bounds"
  | none, _ => .unsupported s!"23.3.3: unpacked port target '{target}' is undeclared"
  | _, none => .unsupported s!"23.3.3: unpacked port actual '{source}' is undeclared"

def CoreMemExec.fromQueue (st : CoreMemState) : Res CoreMemQueue → CoreMemExec
  | .ok (scalarQ, memoryQ) => .ok { state := st, scalarQ, memoryQ }
  | .timeout => .timeout
  | .unsupported msg => .unsupported msg

def CoreMemExec.withLocals (locals : SvState) : CoreMemExec → CoreMemExec
  | .ok result => .ok { result with locals }
  | .timeout => .timeout
  | .unsupported msg => .unsupported msg

def CoreMemExec.append (a b : CoreMemExecResult) : CoreMemExecResult :=
  { state := b.state, scalarQ := a.scalarQ ++ b.scalarQ, memoryQ := a.memoryQ ++ b.memoryQ,
    locals := b.locals }

def setAutomaticLocal (locals : SvState) (name : String) (value : LVec) : SvState :=
  SvState.set locals name value

def CoreMemDesign.execAutomaticDecl (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (name : String) (width : Nat) (init : Option PExpr) : Res SvState := do
  let value ← match init with
    | none => .ok (LVec.xVec width)
    | some expr => E.evalExprLocals env elems st (some width) locals expr
  .ok (setAutomaticLocal locals name (value.resizeU width))

/-! ## Time-zero source statements

An `initial` block is a time-zero process (§4.7), not a cycle edge.  The first
memory wall needs only the source-shaped initialization form used by real
register files: conditional/blocking statements and a run-time `for` whose
body writes one memory cell.  It updates the existing `MemState` directly;
it does not expand cells or turn the initializer into an edge process. -/

mutual

def CoreMemDesign.writeInitialCell (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState)
    (target : PLhs) (name : String) (md : CoreMemDecl) (value : LVec) : Res CoreMemState :=
  match target with
  | .arrayElem _ indices =>
      do
        let idxs ← indices.mapM (E.evalIndex env elems st)
        let signs := indices.map (PExpr.indexSigned env)
        match st.memory.writePathId md.shape.id signs idxs value with
        | some memory => .ok { st with memory }
        | none => .unsupported s!"11.5.1: memory identity for '{name}' is not present"
  | _ => .unsupported "11.5.1: packed or concatenated initial target is outside this E slice"

def CoreMemDesign.execInitialStmt (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → PStmt → Res CoreMemState
  | 0, _ => .timeout
  | fuel + 1, .localDecl _ _ _ => .ok st
  | fuel + 1, .automaticDecl _ _ _ => .ok st
  | fuel + 1, .blockingAssign name value =>
      match E.scalarTarget name with
      | none => .unsupported s!"11.5.1: scalar initial target '{name}' is undeclared"
      | some width => do
          let v ← E.evalAssignExprLocals env elems st (some width) [] value
          .ok (E.setScalarState st name v)
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name =>
          match E.scalarTarget name with
          | none => .unsupported s!"11.5.1: scalar initial target '{name}' is undeclared"
          | some width => do
              let v ← E.evalAssignExprLocals env elems st (some width) [] value
              .ok (E.setScalarState st name v)
      | .arrayElem name indices =>
          match E.memDecl? name with
          | none => .unsupported s!"11.5.1: memory initial target '{name}' is undeclared"
          | some md => do
              let v ← E.evalAssignExprLocals env elems st (some md.shape.elemWidth) [] value
              E.writeInitialCell env elems st target name md v
      | .bitSel .. | .partSel .. =>
          E.execScalarTarget env elems st target value
      | _ => .unsupported "11.5.1: packed or concatenated initial target is outside this E slice"
  | fuel + 1, .ifStmt cond yes no => do
      let cv ← E.evalExpr env elems st (some 1) cond
      if cv.condTrue then E.execInitialStmt env elems st fuel yes
      else match no with
        | none => .ok st
        | some stmt => E.execInitialStmt env elems st fuel stmt
  | fuel + 1, .block body => E.execInitialStmts env elems st fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2Route env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execInitialLoop env elems st fuel values body iterator
  | fuel + 1, .nbaAssign .. | fuel + 1, .nbaAssignL .. =>
      .unsupported "10.4.2: nonblocking assignment in a time-zero initializer"
  | fuel + 1, .caseStmt .. => .unsupported "12.5: case in a time-zero initializer is outside this slice"
  | fuel + 1, .unsupported kind text =>
      match classifySimulationTask kind with
      | .severity => .ok st
      | .terminate => .unsupported (simulationTaskTerminationMessage kind text)
      | .other => .unsupported s!"{kind}: {text}"

def CoreMemDesign.execInitialStmts (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → List PStmt → Res CoreMemState
  | 0, _ => .timeout
  | fuel + 1, [] => .ok st
  | fuel + 1, stmt :: rest => do
      let st' ← E.execInitialStmt env elems st fuel stmt
      E.execInitialStmts env elems st' fuel rest

def CoreMemDesign.execInitialLoop (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → List Int → PStmt → String → Res CoreMemState
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok st
  | fuel + 1, i :: rest, body, iterator => do
      let st' ← E.execInitialStmt (env.bindVal iterator i) elems st fuel body
      E.execInitialLoop env elems st' fuel rest body iterator

end

/-! ## Plain `always @*` activations

The process starts waiting (§9.4.2.2.2).  At a slot boundary its raw reads are
compared with the state before the slot, then the retained blocking body runs
once in source order.  A body that changes one of its own watched reads would
need a second Active-region pass; that cyclic shape stays loud instead of
being silently evaluated with a stale value. -/

def CoreMemDesign.readChangedExpr (E : CoreMemDesign) (before after : CoreMemState)
    (expr : PExpr) : Res Bool :=
  if expr.hasGenvarRef && LeanModels.Sv.PExpr.hasMemoryRead expr then
    .ok true
  else do
    let old ← E.evalExpr E.env E.elems before none expr
    let now ← E.evalExpr E.env E.elems after none expr
    .ok (old != now)

def CoreMemDesign.readChanged (E : CoreMemDesign) (before after : CoreMemState)
    (reads : List PExpr) : Res Bool :=
  match reads with
  | [] => .ok false
  | expr :: rest => do
      if ← E.readChangedExpr before after expr then .ok true
      else E.readChanged before after rest

def CoreMemDesign.readChangedPure (before after : SvState) : List Expr2 → Res Bool
  | [] => .ok false
  | expr :: rest => do
      let old ← evalPure2 before expr
      let now ← evalPure2 after expr
      if old == now then CoreMemDesign.readChangedPure before after rest else .ok true

def CoreMemDesign.readChangedAt (E : CoreMemDesign)
    (before after : CoreMemState) (beforeView afterView : SvState)
    (index : Nat) (reads : List PExpr) : Res Bool :=
  match E.compiledCombReads[index]? with
  | some (some compiled) => CoreMemDesign.readChangedPure beforeView afterView compiled
  | _ =>
      let targets := match E.processes[index]? with
        | some (.comb body) | some (.latch body) => coreMemCombTargets body
        | _ => []
      if !targets.any coreMemPackedTarget then E.readChanged before after reads
      else do
        if ← E.readChanged before after (reads.filter (fun e => !coreMemScalarRead e)) then
          return true
        let scalar := (reads.filter coreMemScalarRead).flatMap
          (coreMemCombScalarRead E.env E.elems targets)
        CoreMemDesign.readChangedPure beforeView afterView scalar

def CoreMemDesign.readChangedImplicitAt (E : CoreMemDesign)
    (before after : CoreMemState) (beforeView afterView : SvState)
    (index : Nat) (reads : List PExpr) : Res Bool :=
  match E.compiledImplicitReads[index]? with
  | some (some compiled) => CoreMemDesign.readChangedPure beforeView afterView compiled
  | _ => E.readChanged before after reads

mutual

def CoreMemDesign.execImplicitLoopValuesFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState) :
    Nat → List Int → PStmt → String → Res (CoreMemState × SvState)
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok (st, locals)
  | fuel + 1, i :: rest, body, iterator => do
      let (st', locals') ← E.execImplicitStmtFuel (env.bindVal iterator i) elems st locals fuel body
      E.execImplicitLoopValuesFuel env elems st' locals' fuel rest body iterator

def CoreMemDesign.execImplicitStmtFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState) :
    Nat → PStmt → Res (CoreMemState × SvState)
  | 0, _ => .timeout
  | fuel + 1, .localDecl _ _ _ => .ok (st, locals)
  | fuel + 1, .automaticDecl name width init => do
      let locals' ← E.execAutomaticDecl env elems st locals name width init
      .ok (st, locals')
  | fuel + 1, .blockingAssign name value =>
      match SvState.lookup locals name with
      | some old => do
          let v ← E.evalAssignExprLocals env elems st (some old.width) locals value
          .ok (st, setAutomaticLocal locals name (v.resizeU old.width))
      | none =>
          match E.scalarTarget name with
          | none => .unsupported s!"9.2.2.2: scalar implicit target '{name}' is undeclared"
          | some width => do
              let v ← E.evalAssignExprLocals env elems st (some width) locals value
              .ok (E.setScalarState st name v, locals)
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name =>
          match SvState.lookup locals name with
          | some old => do
              let v ← E.evalAssignExprLocals env elems st (some old.width) locals value
              .ok (st, setAutomaticLocal locals name (v.resizeU old.width))
          | none =>
              match E.scalarTarget name with
              | none => .unsupported s!"9.2.2.2: scalar implicit target '{name}' is undeclared"
              | some width => do
                  let v ← E.evalAssignExprLocals env elems st (some width) locals value
                  .ok (E.setScalarState st name v, locals)
      | .arrayElem name indices =>
          match E.memDecl? name with
          | none => .unsupported s!"9.2.2.2: memory implicit target '{name}' is undeclared"
          | some md => do
              let v ← E.evalAssignExprLocals env elems st (some md.shape.elemWidth) locals value
              let st' ← E.writeInitialCell env elems st target name md v
              .ok (st', locals)
      | .bitSel .. => do
          let v ← E.evalExprLocals env elems st none locals value
          let st' ← E.execScalarTarget env elems st target (PExpr.lit v)
          .ok (st', locals)
      | _ => .unsupported "9.2.2.2: packed or concatenated implicit target is outside this slice"
  | fuel + 1, .ifStmt cond yes no => do
      let cv ← E.evalExprLocals env elems st (some 1) locals cond
      if cv.condTrue then E.execImplicitStmtFuel env elems st locals fuel yes
      else match no with
        | none => .ok (st, locals)
        | some stmt => E.execImplicitStmtFuel env elems st locals fuel stmt
  | fuel + 1, .block body => E.execImplicitStmtsFuel env elems st locals fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2Route env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execImplicitLoopValuesFuel env elems st locals fuel values body iterator
  | fuel + 1, .caseStmt subject items default? mode check => do
      let sv ← E.evalExprLocals env elems st none locals subject
      match check with
      | .none =>
          let selected ← coreMemSelectCase E env elems st sv mode items default?
          match selected with
          | none => .ok (st, locals)
          | some body => E.execImplicitStmtFuel env elems st locals fuel body
      | qualifier =>
          let n ← coreMemCaseHits E env elems st sv mode items
          if caseClaimOk qualifier default?.isSome n then
            let selected ← coreMemSelectCase E env elems st sv mode items default?
            match selected with
            | none => .ok (st, locals)
            | some body => E.execImplicitStmtFuel env elems st locals fuel body
          else
            .unsupported s!"12.5.3: {caseCheckName qualifier}"
  | fuel + 1, .nbaAssign .. | fuel + 1, .nbaAssignL .. =>
      .unsupported "10.4.2: nonblocking assignment in implicit memory body"
  | fuel + 1, .unsupported kind text =>
      match classifySimulationTask kind with
      | .severity => .ok (st, locals)
      | .terminate => .unsupported (simulationTaskTerminationMessage kind text)
      | .other => .unsupported s!"{kind}: {text}"

def CoreMemDesign.execImplicitStmtsFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState) :
    Nat → List PStmt → Res (CoreMemState × SvState)
  | 0, _ => .timeout
  | fuel + 1, [] => .ok (st, locals)
  | fuel + 1, stmt :: rest => do
      let (st', locals') ← E.execImplicitStmtFuel env elems st locals fuel stmt
      E.execImplicitStmtsFuel env elems st' locals' fuel rest

end

def CoreMemDesign.execImplicitStmt (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (stmt : PStmt) : Res CoreMemState :=
  match E.execImplicitStmtFuel env elems st [] 4096 stmt with
  | .ok (st', _) => .ok st'
  | .timeout => .timeout
  | .unsupported msg => .unsupported msg

def CoreMemDesign.execImplicitStmts (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (stmts : List PStmt) : Res CoreMemState :=
  match E.execImplicitStmtsFuel env elems st [] 4096 stmts with
  | .ok (st', _) => .ok st'
  | .timeout => .timeout
  | .unsupported msg => .unsupported msg

/-! ## `always_comb` activations

`always_comb` has a distinct startup rule from plain `always @*`: it executes
once at time zero (§9.2.2.2), then wakes on changes to the expressions read by
the retained body (§9.2.2.2.1).  The body fragment here is deliberately the
same source-shaped blocking/conditional/blocking subset as the implicit-event
route, with the parser-native plain/inside `case` node handled by the case
matcher below.  `casez`/`casex`, NBA, loops, and unsupported statements remain
loud at their own node; no statement is lowered into a second AST. -/

def CoreMemDesign.evalCombExpr (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (ctx : Option Nat) (e : PExpr) : Res LVec :=
  if LeanModels.Sv.PExpr.hasTestPlusargs e then
    E.evalRuntimeExpr env elems st ctx e
  else if !LeanModels.Sv.PExpr.hasMemoryRead e && !LeanModels.Sv.PExpr.hasFunctionCall e then
    evalPure2 view (instExpr2 env elems ctx e)
  else
    E.evalExpr env elems st ctx e

/-- Evaluate the controlling expression at the point the statement executes. -/
def CoreMemDesign.combIfBranch (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (cond : PExpr) (yes : PStmt) (no : Option PStmt) : Res (Option PStmt) := do
  let cv ← if LeanModels.Sv.PExpr.hasTestPlusargs cond then
    E.evalRuntimeExpr env elems st (some 1) cond
  else E.evalExprLocals env elems st (some 1) locals cond
  return if cv.condTrue then some yes else no

/-- Select the case arm before executing its body (§12.5). A qualified case
checks the match count against the same store used for arm selection. -/
def CoreMemDesign.combCaseBranch (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (subject : PExpr) (items : List (List PExpr × PStmt)) (default? : Option PStmt)
    (mode : CaseMode) (check : CaseCheck) : Res (Option PStmt) := do
  let sv ← E.evalExprLocals env elems st none locals subject
  if check != .none then
    let n ← coreMemCaseHits E env elems st sv mode items
    unless caseClaimOk check default?.isSome n do
      .unsupported s!"12.5.3: {caseCheckName check}"
  coreMemSelectCase E env elems st sv mode items default?

mutual

def CoreMemDesign.execCombLoopValuesFuelAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view locals : SvState)
    (assignmentCtx : Bool) :
    Nat → List Int → PStmt → String → Res (CoreMemState × SvState × SvState)
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok (st, view, locals)
  | fuel + 1, i :: rest, body, iterator => do
      let (st', view', locals') ←
        E.execCombStmtFuelAssign (env.bindVal iterator i) elems st view locals assignmentCtx fuel body
      E.execCombLoopValuesFuelAssign env elems st' view' locals' assignmentCtx fuel rest body iterator

def CoreMemDesign.copyAggregateRoot (E : CoreMemDesign) (st : CoreMemState)
    (target source : String) : Res CoreMemState :=
  match E.aggregateDecl? target, E.aggregateDecl? source with
  | some targetDecl, some sourceDecl =>
      match st.aggregates.cells targetDecl.id, st.aggregates.cells sourceDecl.id with
      | some targetCell, some sourceCell =>
          let aggregates' := { cells := fun id =>
            if id == targetDecl.id then some { targetCell with value := sourceCell.value }
            else st.aggregates.cells id }
          .ok { st with aggregates := aggregates' }
      | none, _ => .unsupported s!"23.2.2: aggregate output target '{target}' has no state cell"
      | _, none => .unsupported s!"23.2.2: aggregate output source '{source}' has no state cell"
  | none, _ => .unsupported s!"23.2.2: aggregate output target '{target}' is undeclared"
  | _, none => .unsupported s!"23.2.2: aggregate output source '{source}' is undeclared"

def CoreMemDesign.execCombStmtFuelAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view locals : SvState)
    (assignmentCtx : Bool) :
    Nat → PStmt → Res (CoreMemState × SvState × SvState)
  | 0, _ => .timeout
  | fuel + 1, .localDecl _ _ _ => .ok (st, view, locals)
  | fuel + 1, .automaticDecl name width init => do
      let locals' ← E.execAutomaticDecl env elems st locals name width init
      .ok (st, view, locals')
  | fuel + 1, .blockingAssign name value =>
      match SvState.lookup locals name with
      | some old => do
          let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
            E.evalRuntimeExpr env elems st (some old.width) value
          else E.evalCombAssignExprLocals assignmentCtx env elems st (some old.width) locals value
          .ok (st, view, setAutomaticLocal locals name (v.resizeU old.width))
      | none =>
          match E.scalarTarget name with
          | none => .unsupported s!"9.2.2.2: scalar always_comb target '{name}' is undeclared"
          | some width => do
              let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
                E.evalRuntimeExpr env elems st (some width) value
              else E.evalCombAssignExprLocals assignmentCtx env elems st (some width) locals value
              let st' := E.setScalarState st name v
              .ok (st', SvState.set view name v, locals)
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name =>
          E.execCombStmtFuelAssign env elems st view locals assignmentCtx fuel (.blockingAssign name value)
      | .arrayElem name indices =>
          match E.memDecl? name with
          | none => do
              let st' ← E.execScalarTarget env elems st target value
              .ok (st', E.scalar.view st'.scalar, locals)
          | some md => do
              let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
                E.evalRuntimeExpr env elems st (some md.shape.elemWidth) value
              else E.evalCombAssignExprLocals assignmentCtx env elems st (some md.shape.elemWidth) locals value
              let st' ← E.writeInitialCell env elems st target name md v
              .ok (st', view, locals)
      | .partSel name msb lsb => do
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "9.2.2.2: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "9.2.2.2: packed part-select bound is unknown"
          if hi < lo then
            .unsupported "9.2.2.2: packed part-select has descending runtime bounds"
          else
            let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
              E.evalRuntimeExpr env elems st (some (hi - lo + 1)) value
            else E.evalCombAssignExprLocals assignmentCtx env elems st (some (hi - lo + 1)) locals value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            .ok (st', E.scalar.view st'.scalar, locals)
      | .aggregateMember base path =>
          match E.aggregateDecl? base with
          | none => .unsupported s!"9.2.2.2: aggregate always_comb target '{base}' is undeclared"
          | some decl => do
              match path, value with
              | [], .aggregateMember source [] => do
                  let st' ← E.copyAggregateRoot st base source
                  .ok (st', E.scalar.view st'.scalar, locals)
              | _, _ =>
                  let steps ← E.evalAggPath env elems st view path
                  match decl.ty.resolve? steps with
                  | none => .unsupported "9.2.2.2: aggregate always_comb target path is invalid"
                  | some ty => do
                      let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
                        E.evalRuntimeExpr env elems st (some ty.width) value
                      else E.evalCombAssignExprLocals assignmentCtx env elems st (some ty.width) locals value
                      match st.aggregates.write? decl.id steps (Val.ofLVec ty v) with
                      | none => .unsupported "9.2.2.2: aggregate always_comb target path is not writable"
                      | some aggregates' => .ok ({ st with aggregates := aggregates' }, view, locals)
      | .bitSel .. => do
          let st' ← E.execScalarTarget env elems st target value
          .ok (st', E.scalar.view st'.scalar, locals)
      | _ => .unsupported "9.2.2.2: packed or concatenated always_comb target is outside this slice"
  | fuel + 1, .ifStmt cond yes no => do
      match ← E.combIfBranch env elems st locals cond yes no with
      | some body => E.execCombStmtFuelAssign env elems st view locals assignmentCtx fuel body
      | none => .ok (st, view, locals)
  | fuel + 1, .block body => E.execCombStmtsFuelAssign env elems st view locals assignmentCtx fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2Route env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execCombLoopValuesFuelAssign env elems st view locals assignmentCtx fuel values body iterator
  | fuel + 1, .caseStmt subject items default? mode check => do
      match ← E.combCaseBranch env elems st locals subject items default? mode check with
      | some body => E.execCombStmtFuelAssign env elems st view locals assignmentCtx fuel body
      | none => .ok (st, view, locals)
  | fuel + 1, .nbaAssign .. | fuel + 1, .nbaAssignL .. =>
      .unsupported "10.4.2: nonblocking assignment in always_comb body"
  | fuel + 1, .unsupported kind text =>
      match classifySimulationTask kind with
      | .severity => .ok (st, view, locals)
      | .terminate => .unsupported (simulationTaskTerminationMessage kind text)
      | .other => .unsupported s!"{kind}: {text}"

def CoreMemDesign.execCombStmtsFuelAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view locals : SvState)
    (assignmentCtx : Bool) :
    Nat → List PStmt → Res (CoreMemState × SvState × SvState)
  | 0, _ => .timeout
  | fuel + 1, [] => .ok (st, view, locals)
  | fuel + 1, stmt :: rest => do
      let (st', view', locals') ← E.execCombStmtFuelAssign env elems st view locals assignmentCtx fuel stmt
      E.execCombStmtsFuelAssign env elems st' view' locals' assignmentCtx fuel rest

end

mutual

def CoreMemDesign.execCombLoopValuesFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view locals : SvState) :
    Nat → List Int → PStmt → String → Res (CoreMemState × SvState × SvState)
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok (st, view, locals)
  | fuel + 1, i :: rest, body, iterator => do
      let (st', view', locals') ←
        E.execCombStmtFuel (env.bindVal iterator i) elems st view locals fuel body
      E.execCombLoopValuesFuel env elems st' view' locals' fuel rest body iterator

def CoreMemDesign.execCombStmtFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view locals : SvState) :
    Nat → PStmt → Res (CoreMemState × SvState × SvState)
  | 0, _ => .timeout
  | fuel + 1, .localDecl _ _ _ => .ok (st, view, locals)
  | fuel + 1, .automaticDecl name width init => do
      let locals' ← E.execAutomaticDecl env elems st locals name width init
      .ok (st, view, locals')
  | fuel + 1, .blockingAssign name value =>
      match SvState.lookup locals name with
      | some old => do
          let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
            E.evalRuntimeExpr env elems st (some old.width) value
          else E.evalExprLocals env elems st (some old.width) locals value
          .ok (st, view, setAutomaticLocal locals name (v.resizeU old.width))
      | none =>
          match E.scalarTarget name with
          | none => .unsupported s!"9.2.2.2: scalar always_comb target '{name}' is undeclared"
          | some width => do
              let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
                E.evalRuntimeExpr env elems st (some width) value
              else E.evalExprLocals env elems st (some width) locals value
              let st' := E.setScalarState st name v
              .ok (st', SvState.set view name v, locals)
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name =>
          E.execCombStmtFuel env elems st view locals fuel (.blockingAssign name value)
      | .arrayElem name indices =>
          match E.memDecl? name with
          | none => do
              let st' ← E.execScalarTarget env elems st target value
              .ok (st', E.scalar.view st'.scalar, locals)
          | some md => do
              let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
                E.evalRuntimeExpr env elems st (some md.shape.elemWidth) value
              else E.evalExprLocals env elems st (some md.shape.elemWidth) locals value
              let st' ← E.writeInitialCell env elems st target name md v
              .ok (st', view, locals)
      | .partSel name msb lsb => do
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "9.2.2.2: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "9.2.2.2: packed part-select bound is unknown"
          if hi < lo then
            .unsupported "9.2.2.2: packed part-select has descending runtime bounds"
          else
            let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
              E.evalRuntimeExpr env elems st (some (hi - lo + 1)) value
            else E.evalExprLocals env elems st (some (hi - lo + 1)) locals value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            .ok (st', E.scalar.view st'.scalar, locals)
      | .aggregateMember base path =>
          match E.aggregateDecl? base with
          | none => .unsupported s!"9.2.2.2: aggregate always_comb target '{base}' is undeclared"
          | some decl => do
              match path, value with
              | [], .aggregateMember source [] => do
                  let st' ← E.copyAggregateRoot st base source
                  .ok (st', E.scalar.view st'.scalar, locals)
              | _, _ =>
                  let steps ← E.evalAggPath env elems st view path
                  match decl.ty.resolve? steps with
                  | none => .unsupported "9.2.2.2: aggregate always_comb target path is invalid"
                  | some ty => do
                      let v ← if LeanModels.Sv.PExpr.hasTestPlusargs value then
                        E.evalRuntimeExpr env elems st (some ty.width) value
                      else E.evalExprLocals env elems st (some ty.width) locals value
                      match st.aggregates.write? decl.id steps (Val.ofLVec ty v) with
                      | none => .unsupported "9.2.2.2: aggregate always_comb target path is not writable"
                      | some aggregates' => .ok ({ st with aggregates := aggregates' }, view, locals)
      | .bitSel .. => do
          let st' ← E.execScalarTarget env elems st target value
          .ok (st', E.scalar.view st'.scalar, locals)
      | _ => .unsupported "9.2.2.2: packed or concatenated always_comb target is outside this slice"
  | fuel + 1, .ifStmt cond yes no => do
      match ← E.combIfBranch env elems st locals cond yes no with
      | some body => E.execCombStmtFuel env elems st view locals fuel body
      | none => .ok (st, view, locals)
  | fuel + 1, .block body => E.execCombStmtsFuel env elems st view locals fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2Route env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execCombLoopValuesFuel env elems st view locals fuel values body iterator
  | fuel + 1, .caseStmt subject items default? mode check => do
      match ← E.combCaseBranch env elems st locals subject items default? mode check with
      | some body => E.execCombStmtFuel env elems st view locals fuel body
      | none => .ok (st, view, locals)
  | fuel + 1, .nbaAssign .. | fuel + 1, .nbaAssignL .. =>
      .unsupported "10.4.2: nonblocking assignment in always_comb body"
  | fuel + 1, .unsupported kind text =>
      match classifySimulationTask kind with
      | .severity => .ok (st, view, locals)
      | .terminate => .unsupported (simulationTaskTerminationMessage kind text)
      | .other => .unsupported s!"{kind}: {text}"

def CoreMemDesign.execCombStmtsFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view locals : SvState) :
    Nat → List PStmt → Res (CoreMemState × SvState × SvState)
  | 0, _ => .timeout
  | fuel + 1, [] => .ok (st, view, locals)
  | fuel + 1, stmt :: rest => do
      let (st', view', locals') ← E.execCombStmtFuel env elems st view locals fuel stmt
      E.execCombStmtsFuel env elems st' view' locals' fuel rest

end

def CoreMemDesign.execCombStmtAtView (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState) (stmt : PStmt) :
    Res (CoreMemState × SvState) :=
  do
    let (st', view', _) ← E.execCombStmtFuel env elems st view [] 4096 stmt
    .ok (st', view')

def CoreMemDesign.execCombStmtAtViewMode (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (assignmentCtx : Bool) (stmt : PStmt) : Res (CoreMemState × SvState) := do
    let (st', view', _) ← E.execCombStmtFuelAssign env elems st view [] assignmentCtx 4096 stmt
    .ok (st', view')

def CoreMemDesign.execCombStmtAtViewAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState) (stmt : PStmt) :
    Res (CoreMemState × SvState) :=
  E.execCombStmtAtViewMode env elems st view true stmt

/-! A scalar blocking leaf through the public executor has the same exact
result as the retained cursor's leaf.  The evaluator value is supplied by
the caller, while the target and local-frame premises select the scalar arm
of the parser-native statement executor. -/
theorem CoreMemDesign.execCombStmtAtView_blocking_scalar
    {E : CoreMemDesign} {env : IEnv} {st : CoreMemState} {view locals : SvState}
    {n : String} {value : PExpr} {width : Nat} {v : LVec}
    (hlocal : SvState.lookup locals n = none)
    (hlocals : locals = [])
    (htarget : E.scalarTarget n = some width)
    (htest : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasTestPlusargs value = false)
    (hvalue : E.evalExprLocals env E.elems st (some width) locals value = .ok v) :
    E.execCombStmtAtView env E.elems st view (.blockingAssign n value) =
      .ok (E.setScalarState st n v, SvState.set view n v) := by
  subst locals
  simp [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel,
    CoreMemDesign.execCombStmtFuelAssign, CoreMemDesign.evalCombAssignExprLocals,
    htarget, htest, hvalue]

theorem CoreMemDesign.execCombStmtAtView_two_blocking_scalar
    {E : CoreMemDesign} {env : IEnv} {st : CoreMemState} {view locals : SvState}
    {n m : String} {eN eM : PExpr} {widthN widthM : Nat} {vN vM : LVec}
    (hlocalN : SvState.lookup locals n = none)
    (hlocalM : SvState.lookup locals m = none)
    (hlocals : locals = [])
    (htargetN : E.scalarTarget n = some widthN)
    (htargetM : E.scalarTarget m = some widthM)
    (htestN : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasTestPlusargs eN = false)
    (htestM : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasTestPlusargs eM = false)
    (hvalueN : E.evalExprLocals env E.elems st (some widthN) locals eN = .ok vN)
    (hvalueM : E.evalExprLocals env E.elems (E.setScalarState st n vN)
      (some widthM) locals eM = .ok vM) :
    E.execCombStmtAtView env E.elems st view
        (.block [.blockingAssign n eN, .blockingAssign m eM]) =
      .ok (E.setScalarState (E.setScalarState st n vN) m vM,
        SvState.set (SvState.set view n vN) m vM) := by
  subst locals
  simp [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel,
    CoreMemDesign.execCombStmtFuelAssign, CoreMemDesign.execCombStmtsFuel,
    CoreMemDesign.execCombStmtsFuelAssign, CoreMemDesign.evalCombAssignExprLocals,
    htargetN, htargetM, htestN, htestM,
    hvalueN, hvalueM]

def CoreMemDesign.execCombStmt (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (stmt : PStmt) : Res CoreMemState :=
  do
    let (st', view') ← E.execCombStmtAtView env elems st (E.scalar.view st.scalar) stmt
    .ok (E.compactScalar st' view')


def CoreMemDesign.runImplicitAt (E : CoreMemDesign) (before current : CoreMemState)
    (beforeView currentView : SvState) (index : Nat) :
    List CoreMemProc → Res CoreMemState
  | [] => .ok current
  | .primitive _ _ _ :: rest =>
      E.runImplicitAt before current beforeView currentView (index + 1) rest
  | .implicit body :: rest => do
      let reads := coreMemExternalReadExprs body
      let ready ← E.readChangedImplicitAt before current beforeView currentView index reads
      if !ready then
        E.runImplicitAt before current beforeView currentView (index + 1) rest
      else
        let after ← E.execImplicitStmt E.env E.elems current body
        let afterView := E.scalar.view after.scalar
        let rearmed ← E.readChangedImplicitAt current after currentView afterView index reads
        if rearmed then
          .unsupported
            "ProceduralBlockSymbol:Always: implicit event process re-triggered in one active pass"
        else
          E.runImplicitAt before after beforeView afterView (index + 1) rest
  | .event _ _ :: rest => E.runImplicitAt before current beforeView currentView (index + 1) rest
  | .assign _ _ :: rest => E.runImplicitAt before current beforeView currentView (index + 1) rest
  | .edge _ :: rest => E.runImplicitAt before current beforeView currentView (index + 1) rest
  | .initial _ :: rest => E.runImplicitAt before current beforeView currentView (index + 1) rest
  | .comb _ :: rest => E.runImplicitAt before current beforeView currentView (index + 1) rest
  | .latch _ :: rest => E.runImplicitAt before current beforeView currentView (index + 1) rest
  | .unsupported kind text :: _ => .unsupported s!"{kind}: {text}"

def CoreMemDesign.runImplicitPass (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runImplicitAt before current (E.scalar.view before.scalar)
    (E.scalar.view current.scalar) 0 procs

/-! Plain `always @*` processes are scheduled in the active region.  A
source-order pass can wake a process that appeared earlier in the source, as
in `y = t;` followed by `t = a;`.  Re-run the retained processes until the
scalar view is unchanged.  The bound is a loud guard for oscillating reactive
regions, so no simulator-specific fixed point is selected. -/
def CoreMemDesign.runImplicitQuiesce (E : CoreMemDesign) (limit : Nat)
    (before current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: implicit event region did not quiesce within the canonical E bound"
  | n + 1 => do
      let next ← E.runImplicitPass before current procs
      let beforeView := E.scalar.view before.scalar
      let nextView := E.scalar.view next.scalar
      if beforeView == nextView then
        .ok next
      else
        E.runImplicitQuiesce n current next procs

def CoreMemDesign.runImplicit (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runImplicitQuiesce 4096 before current procs

def CoreMemDesign.runCombInitialWithViewMode (E : CoreMemDesign) (assignmentCtx : Bool)
    (current : CoreMemState) (view : SvState) : List CoreMemProc → Res (CoreMemState × SvState)
  | [] => .ok (current, view)
  | .primitive _ _ _ :: rest => E.runCombInitialWithViewMode assignmentCtx current view rest
  | .comb body :: rest => do
      let (after, view') ← if assignmentCtx then
        E.execCombStmtAtViewAssign E.env E.elems current view body
      else E.execCombStmtAtView E.env E.elems current view body
      E.runCombInitialWithViewMode assignmentCtx (E.compactScalar after view') view' rest
  | .latch body :: rest => do
      let (after, view') ← if assignmentCtx then
        E.execCombStmtAtViewAssign E.env E.elems current view body
      else E.execCombStmtAtView E.env E.elems current view body
      E.runCombInitialWithViewMode assignmentCtx (E.compactScalar after view') view' rest
  | _ :: rest => E.runCombInitialWithViewMode assignmentCtx current view rest

def CoreMemDesign.runCombInitialWithView (E : CoreMemDesign) (current : CoreMemState)
    (view : SvState) : List CoreMemProc → Res (CoreMemState × SvState)
  | [] => .ok (current, view)
  | .primitive _ _ _ :: rest => E.runCombInitialWithView current view rest
  | .comb body :: rest => do
      let (after, view') ← E.execCombStmtAtView E.env E.elems current view body
      E.runCombInitialWithView (E.compactScalar after view') view' rest
  | .latch body :: rest => do
      let (after, view') ← E.execCombStmtAtView E.env E.elems current view body
      E.runCombInitialWithView (E.compactScalar after view') view' rest
  | _ :: rest => E.runCombInitialWithView current view rest

def CoreMemDesign.runCombInitialWithViewAssign (E : CoreMemDesign) (current : CoreMemState)
    (view : SvState) : List CoreMemProc → Res (CoreMemState × SvState) :=
  E.runCombInitialWithViewMode true current view

/-! The canonical initial combinational runner preserves the scalar leaf
equation supplied by the exact executor bridge. -/
theorem CoreMemDesign.runCombInitialWithView_blocking_scalar
    {E : CoreMemDesign} {st : CoreMemState} {view locals : SvState}
    {env : IEnv} {n : String} {value : PExpr} {width : Nat} {v : LVec}
    (hlocal : SvState.lookup locals n = none)
    (hlocals : locals = [])
    (htarget : E.scalarTarget n = some width)
    (htest : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasTestPlusargs value = false)
    (hvalue : E.evalExprLocals env E.elems st (some width) locals value = .ok v)
    (hproc : env = E.env) :
    E.runCombInitialWithView st view
        [.comb (.blockingAssign n value)] =
      .ok (E.compactScalar (E.setScalarState st n v) (SvState.set view n v),
        SvState.set view n v) := by
  subst env
  subst locals
  simp [CoreMemDesign.runCombInitialWithView,
    CoreMemDesign.runCombInitialWithViewMode, CoreMemDesign.execCombStmtAtViewMode,
    CoreMemDesign.evalCombAssignExprLocals,
    CoreMemDesign.execCombStmtAtView_blocking_scalar hlocal rfl htarget htest hvalue]

theorem CoreMemDesign.runCombInitialWithView_two_blocking_scalar
    {E : CoreMemDesign} {st : CoreMemState} {view : SvState}
    {n m : String} {eN eM : PExpr} {widthN widthM : Nat} {vN vM : LVec}
    (htargetN : E.scalarTarget n = some widthN)
    (htargetM : E.scalarTarget m = some widthM)
    (htestN : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasTestPlusargs eN = false)
    (htestM : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasTestPlusargs eM = false)
    (hvalueN : E.evalExprLocals E.env E.elems st (some widthN) [] eN = .ok vN)
    (hcompactN : E.compactScalar (E.setScalarState st n vN)
        (SvState.set view n vN) = E.setScalarState st n vN)
    (hvalueM : E.evalExprLocals E.env E.elems (E.setScalarState st n vN)
        (some widthM) [] eM = .ok vM) :
    E.runCombInitialWithView st view
        [.comb (.blockingAssign n eN), .comb (.blockingAssign m eM)] =
      .ok (E.compactScalar
        (E.setScalarState (E.setScalarState st n vN) m vM)
        (SvState.set (SvState.set view n vN) m vM),
        SvState.set (SvState.set view n vN) m vM) := by
  simp [CoreMemDesign.runCombInitialWithView,
    CoreMemDesign.runCombInitialWithViewMode, CoreMemDesign.execCombStmtAtViewMode,
    CoreMemDesign.evalCombAssignExprLocals,
    CoreMemDesign.execCombStmtAtView_blocking_scalar (locals := [])
      (n := n) (value := eN) (v := vN) (hlocal := rfl)
      (hlocals := rfl) htargetN htestN hvalueN,
    hcompactN,
    CoreMemDesign.execCombStmtAtView_blocking_scalar (locals := [])
      (n := m) (value := eM) (v := vM) (hlocal := rfl)
      (hlocals := rfl) htargetM htestM hvalueM]

def CoreMemDesign.runCombInitial (E : CoreMemDesign) (current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs => do
  let (after, _) ← E.runCombInitialWithView current (E.scalar.view current.scalar) procs
  .ok after

def CoreMemDesign.runCombInitialAssign (E : CoreMemDesign) (current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs => do
  let (after, _) ← E.runCombInitialWithViewAssign current (E.scalar.view current.scalar) procs
  .ok after

def CoreMemDesign.runCombInitialQuiesce (E : CoreMemDesign) (limit : Nat)
    (current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: always_comb startup region did not quiesce within the canonical E bound"
  | n + 1 => do
      let next ← E.runCombInitial current procs
      let beforeView := E.scalar.view current.scalar
      let nextView := E.scalar.view next.scalar
      if beforeView == nextView then
        .ok next
      else
        E.runCombInitialQuiesce n next procs

def CoreMemDesign.runCombInitialQuiesceAssign (E : CoreMemDesign) (limit : Nat)
    (current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: always_comb startup region did not quiesce within the canonical E bound"
  | n + 1 => do
      let next ← E.runCombInitialAssign current procs
      let beforeView := E.scalar.view current.scalar
      let nextView := E.scalar.view next.scalar
      if beforeView == nextView then
        .ok next
      else
        E.runCombInitialQuiesceAssign n next procs

def CoreMemDesign.runCombAtMode (E : CoreMemDesign) (assignmentCtx : Bool)
    (before : CoreMemState)
    (beforeView : SvState) (current : CoreMemState) (currentView : SvState)
    (index : Nat) : List CoreMemProc → Res CoreMemState
  | [] => .ok current
  | .primitive _ _ _ :: rest =>
      E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
  | .comb body :: rest => do
      let reads := coreMemCombExternalReadExprs body
      let ready ← if reads.any LeanModels.Sv.PExpr.hasAggregateMember then
        -- Aggregate reads are stored outside the scalar view.  Their exact
        -- source-shaped value is checked by the aggregate executor, so the
        -- scalar sensitivity cache cannot compare them without reparsing or
        -- flattening the aggregate (§9.2.2.2.1).
        .ok true
      else E.readChangedAt before current beforeView currentView index reads
      if !ready then
        E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
      else
        let (after, afterView) ← if assignmentCtx then
          E.execCombStmtAtViewAssign E.env E.elems current currentView body
        else E.execCombStmtAtView E.env E.elems current currentView body
        let after := E.compactScalar after afterView
        E.runCombAtMode assignmentCtx before beforeView after afterView (index + 1) rest
  | .assign _ _ :: rest =>
      E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
  | .edge _ :: rest =>
      E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
  | .initial _ :: rest =>
      E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
  | .implicit _ :: rest =>
      E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
  | .event _ _ :: rest =>
      E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
  | .latch body :: rest => do
      let reads := coreMemCombExternalReadExprs body
      let ready ← if reads.any LeanModels.Sv.PExpr.hasAggregateMember then
        .ok true
      else E.readChangedAt before current beforeView currentView index reads
      if !ready then
        E.runCombAtMode assignmentCtx before beforeView current currentView (index + 1) rest
      else
        let (after, afterView) ← if assignmentCtx then
          E.execCombStmtAtViewAssign E.env E.elems current currentView body
        else E.execCombStmtAtView E.env E.elems current currentView body
        let after := E.compactScalar after afterView
        E.runCombAtMode assignmentCtx before beforeView after afterView (index + 1) rest
  | .unsupported kind text :: _ => .unsupported s!"{kind}: {text}"

def CoreMemDesign.runCombAt (E : CoreMemDesign) (before : CoreMemState)
    (beforeView : SvState) (current : CoreMemState) (currentView : SvState)
    (index : Nat) : List CoreMemProc → Res CoreMemState
  | [] => .ok current
  | .primitive _ _ _ :: rest => E.runCombAt before beforeView current currentView (index + 1) rest
  | .comb body :: rest => do
      let reads := coreMemCombExternalReadExprs body
      let ready ← if reads.any LeanModels.Sv.PExpr.hasAggregateMember then
        .ok true
      else E.readChangedAt before current beforeView currentView index reads
      if !ready then
        E.runCombAt before beforeView current currentView (index + 1) rest
      else
        let (after, afterView) ← E.execCombStmtAtView E.env E.elems current currentView body
        let after := E.compactScalar after afterView
        E.runCombAt before beforeView after afterView (index + 1) rest
  | .assign _ _ :: rest => E.runCombAt before beforeView current currentView (index + 1) rest
  | .edge _ :: rest => E.runCombAt before beforeView current currentView (index + 1) rest
  | .initial _ :: rest => E.runCombAt before beforeView current currentView (index + 1) rest
  | .implicit _ :: rest => E.runCombAt before beforeView current currentView (index + 1) rest
  | .event _ _ :: rest => E.runCombAt before beforeView current currentView (index + 1) rest
  | .latch body :: rest => do
      let reads := coreMemCombExternalReadExprs body
      let ready ← if reads.any LeanModels.Sv.PExpr.hasAggregateMember then
        .ok true
      else E.readChangedAt before current beforeView currentView index reads
      if !ready then
        E.runCombAt before beforeView current currentView (index + 1) rest
      else
        let (after, afterView) ← E.execCombStmtAtView E.env E.elems current currentView body
        let after := E.compactScalar after afterView
        E.runCombAt before beforeView after afterView (index + 1) rest
  | .unsupported kind text :: _ => .unsupported s!"{kind}: {text}"

def CoreMemDesign.runCombAtAssign (E : CoreMemDesign) (before : CoreMemState)
    (beforeView : SvState) (current : CoreMemState) (currentView : SvState)
    (index : Nat) : List CoreMemProc → Res CoreMemState :=
  E.runCombAtMode true before beforeView current currentView index

def CoreMemDesign.runCombPass (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runCombAt before (E.scalar.view before.scalar) current
    (E.scalar.view current.scalar) 0 procs

def CoreMemDesign.runCombPassAssign (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runCombAtAssign before (E.scalar.view before.scalar) current
    (E.scalar.view current.scalar) 0 procs

def CoreMemDesign.runCombQuiesce (E : CoreMemDesign) (limit : Nat)
    (before current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: always_comb region did not quiesce within the canonical E bound"
  | n + 1 => do
      let next ← E.runCombPass before current procs
      let beforeView := E.scalar.view before.scalar
      let nextView := E.scalar.view next.scalar
      if beforeView == nextView then
        .ok next
      else
        E.runCombQuiesce n current next procs

def CoreMemDesign.runCombQuiesceAssign (E : CoreMemDesign) (limit : Nat)
    (before current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: always_comb region did not quiesce within the canonical E bound"
  | n + 1 => do
      let next ← E.runCombPassAssign before current procs
      let beforeView := E.scalar.view before.scalar
      let nextView := E.scalar.view next.scalar
      if beforeView == nextView then
        .ok next
      else
        E.runCombQuiesceAssign n current next procs

def CoreMemDesign.runComb (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runCombQuiesce 4096 before current procs

def CoreMemDesign.runCombAssign (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runCombQuiesceAssign 4096 before current procs

/- A blocking edge write updates the retained state immediately.  The same
one-rank source-shaped memory target used by the initializer and combinational
routes is accepted here; NBA targets continue through `issueTarget` below. -/
def CoreMemDesign.execBlockingTargetAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (target : PLhs)
    (value : PExpr) : Res CoreMemState :=
  match target with
  | .ident name =>
      match E.scalarTarget name with
      | none => .unsupported s!"9.2.2.1: scalar edge target '{name}' is undeclared"
      | some width => do
          let v ← E.evalAssignExprLocals env elems st (some width) [] value
          .ok (E.setScalarState st name v)
  | .arrayElem name indices =>
      match E.memDecl? name with
      | none => E.execScalarTarget env elems st (.arrayElem name indices) value
      | some md =>
          do
            let v ← E.evalAssignExprLocals env elems st (some md.shape.elemWidth) [] value
            E.writeInitialCell env elems st target name md v
  | target => E.execScalarTarget env elems st target value

def CoreMemDesign.execBlockingIdentLocalAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (name : String) (value : PExpr) : Res (CoreMemState × SvState) :=
  match SvState.lookup locals name with
  | some old => do
      let v ← E.evalAssignExprLocals env elems st (some old.width) locals value
      .ok (st, setAutomaticLocal locals name (v.resizeU old.width))
  | none => do
      let st' ← E.execBlockingTargetAssign env elems st (.ident name) value
      .ok (st', locals)

mutual

def CoreMemDesign.execStmtFuelAssign (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → PStmt → CoreMemExec
  | 0, _ => .timeout
  | fuel + 1, .localDecl _ _ _ => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, .automaticDecl name width init => do
      let locals' ← E.execAutomaticDecl env elems st locals name width init
      .ok { state := st, scalarQ := [], memoryQ := [], locals := locals' }
  | fuel + 1, .nbaAssign target value =>
      match SvState.lookup locals target with
      | some _ => .unsupported "10.4.2: nonblocking assignment to an automatic local is outside this E activation"
      | none =>
          match E.scalarTarget target with
          | none => .unsupported s!"11.5.1: scalar NBA target '{target}' is undeclared"
          | some width => do
              let v ← E.evalAssignExprLocals env elems st (some width) locals value
              CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueTarget env elems st (.ident target) v))
  | fuel + 1, .nbaAssignL target value =>
      match target with
      | .ident name =>
          match SvState.lookup locals name with
          | some _ => .unsupported "10.4.2: nonblocking assignment to an automatic local is outside this E activation"
          | none =>
              match E.scalarTarget name with
              | none => .unsupported s!"11.5.1: scalar NBA target '{name}' is undeclared"
              | some width => do
                  let v ← E.evalAssignExprLocals env elems st (some width) locals value
                  CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueTarget env elems st target v))
      | .arrayElem name indices =>
          match E.memDecl? name with
          | none => do
              let (_, width) ← E.scalarLhs2 env elems target
              let v ← E.evalAssignExprLocals env elems st (some width) locals value
              CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueScalarTarget env elems st target v))
          | some md =>
              do
                let v ← E.evalAssignExprLocals env elems st (some md.shape.elemWidth) locals value
                CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueTarget env elems st target v))
      | target => do
          let (_, width) ← E.scalarLhs2 env elems target
          let v ← E.evalAssignExprLocals env elems st (some width) locals value
          CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueScalarTarget env elems st target v))
  | fuel + 1, .blockingAssign name value => do
      let (st', locals') ← E.execBlockingIdentLocalAssign env elems st locals name value
      .ok { state := st', scalarQ := [], memoryQ := [], locals := locals' }
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name => do
          let (st', locals') ← E.execBlockingIdentLocalAssign env elems st locals name value
          .ok { state := st', scalarQ := [], memoryQ := [], locals := locals' }
      | _ => do
          let st' ← E.execBlockingTargetAssign env elems st target value
          .ok { state := st', scalarQ := [], memoryQ := [], locals }
  | fuel + 1, .ifStmt cond yes no => do
      let cv ← E.evalExprLocals env elems st (some 1) locals cond
      if cv.condTrue then E.execStmtFuelAssign env elems st locals fuel yes
      else match no with
        | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
        | some s => E.execStmtFuelAssign env elems st locals fuel s
  | fuel + 1, .block body => E.execStmtsFuelAssign env elems st locals fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2 env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execLoopValuesFuelAssign env elems st locals fuel values body iterator
  | fuel + 1, .caseStmt subject items default? mode check => do
      let sv ← E.evalExprLocals env elems st none locals subject
      match check with
      | .none =>
          let selected ← coreMemSelectCase E env elems st sv mode items default?
          match selected with
          | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
          | some body => E.execStmtFuelAssign env elems st locals fuel body
      | qualifier =>
          let n ← coreMemCaseHits E env elems st sv mode items
          if caseClaimOk qualifier default?.isSome n then
            let selected ← coreMemSelectCase E env elems st sv mode items default?
            match selected with
            | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
            | some body => E.execStmtFuelAssign env elems st locals fuel body
          else
            .unsupported s!"12.5.3: {caseCheckName qualifier}"
  | fuel + 1, .unsupported kind text =>
      match classifySimulationTask kind with
      | .severity => .ok { state := st, scalarQ := [], memoryQ := [], locals }
      | .terminate => .unsupported (simulationTaskTerminationMessage kind text)
      | .other => .unsupported s!"{kind}: {text}"

def CoreMemDesign.execStmtsFuelAssign (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → List PStmt → CoreMemExec
  | 0, _ => .timeout
  | fuel + 1, [] => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, stmt :: rest => do
      let a ← E.execStmtFuelAssign env elems st locals fuel stmt
      let b ← E.execStmtsFuelAssign env elems a.state a.locals fuel rest
      .ok (CoreMemExec.append a b)

def CoreMemDesign.execLoopValuesFuelAssign (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → List Int → PStmt → String → CoreMemExec
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, i :: rest, body, iterator => do
      let a ← E.execStmtFuelAssign (env.bindVal iterator i) elems st locals fuel body
      let b ← E.execLoopValuesFuelAssign env elems a.state a.locals fuel rest body iterator
      .ok (CoreMemExec.append a b)

end

def CoreMemDesign.execBlockingTarget (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (target : PLhs)
    (value : PExpr) : Res CoreMemState :=
  match target with
  | .ident name =>
      match E.scalarTarget name with
      | none => .unsupported s!"9.2.2.1: scalar edge target '{name}' is undeclared"
      | some width => do
          let v ← E.evalExpr env elems st (some width) value
          .ok (E.setScalarState st name v)
  | .arrayElem name indices =>
      match E.memDecl? name with
      | none => E.execScalarTarget env elems st (.arrayElem name indices) value
      | some md =>
          do
            let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
            E.writeInitialCell env elems st target name md v
  | target => E.execScalarTarget env elems st target value

def CoreMemDesign.execBlockingIdentLocal (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (name : String) (value : PExpr) : Res (CoreMemState × SvState) :=
  match SvState.lookup locals name with
  | some old => do
      let v ← E.evalExprLocals env elems st (some old.width) locals value
      .ok (st, setAutomaticLocal locals name (v.resizeU old.width))
  | none => do
      let st' ← E.execBlockingTarget env elems st (.ident name) value
      .ok (st', locals)

mutual

def CoreMemDesign.execStmtFuel (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → PStmt → CoreMemExec
  | 0, _ => .timeout
  | fuel + 1, .localDecl _ _ _ => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, .automaticDecl name width init => do
      let locals' ← E.execAutomaticDecl env elems st locals name width init
      .ok { state := st, scalarQ := [], memoryQ := [], locals := locals' }
  | fuel + 1, .nbaAssign target value =>
      match SvState.lookup locals target with
      | some _ => .unsupported "10.4.2: nonblocking assignment to an automatic local is outside this E activation"
      | none =>
          match E.scalarTarget target with
          | none => .unsupported s!"11.5.1: scalar NBA target '{target}' is undeclared"
          | some width => do
              let v ← E.evalExprLocals env elems st (some width) locals value
              CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueTarget env elems st (.ident target) v))
  | fuel + 1, .nbaAssignL target value =>
      match target with
      | .ident name =>
          match SvState.lookup locals name with
          | some _ => .unsupported "10.4.2: nonblocking assignment to an automatic local is outside this E activation"
          | none =>
              match E.scalarTarget name with
              | none => .unsupported s!"11.5.1: scalar NBA target '{name}' is undeclared"
              | some width => do
                  let v ← E.evalExprLocals env elems st (some width) locals value
                  CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueTarget env elems st target v))
      | .arrayElem name indices =>
          match E.memDecl? name with
          | none => do
              let (_, width) ← E.scalarLhs2 env elems target
              let v ← E.evalExprLocals env elems st (some width) locals value
              CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueScalarTarget env elems st target v))
          | some md =>
              do
                let v ← E.evalExprLocals env elems st (some md.shape.elemWidth) locals value
                CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueTarget env elems st target v))
      | target => do
          let (_, width) ← E.scalarLhs2 env elems target
          let v ← E.evalExprLocals env elems st (some width) locals value
          CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueScalarTarget env elems st target v))
  | fuel + 1, .blockingAssign name value => do
      let (st', locals') ← E.execBlockingIdentLocal env elems st locals name value
      .ok { state := st', scalarQ := [], memoryQ := [], locals := locals' }
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name => do
          let (st', locals') ← E.execBlockingIdentLocal env elems st locals name value
          .ok { state := st', scalarQ := [], memoryQ := [], locals := locals' }
      | _ => do
          let st' ← E.execBlockingTarget env elems st target value
          .ok { state := st', scalarQ := [], memoryQ := [], locals }
  | fuel + 1, .ifStmt cond yes no => do
      let cv ← E.evalExprLocals env elems st (some 1) locals cond
      if cv.condTrue then E.execStmtFuel env elems st locals fuel yes
      else match no with
        | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
        | some s => E.execStmtFuel env elems st locals fuel s
  | fuel + 1, .block body => E.execStmtsFuel env elems st locals fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2 env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execLoopValuesFuel env elems st locals fuel values body iterator
  | fuel + 1, .caseStmt subject items default? mode check => do
      let sv ← E.evalExprLocals env elems st none locals subject
      match check with
      | .none =>
          let selected ← coreMemSelectCase E env elems st sv mode items default?
          match selected with
          | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
          | some body => E.execStmtFuel env elems st locals fuel body
      | qualifier =>
          let n ← coreMemCaseHits E env elems st sv mode items
          if caseClaimOk qualifier default?.isSome n then
            let selected ← coreMemSelectCase E env elems st sv mode items default?
            match selected with
            | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
            | some body => E.execStmtFuel env elems st locals fuel body
          else .unsupported s!"12.5.3: {caseCheckName qualifier}"
  | fuel + 1, .unsupported kind text =>
      match classifySimulationTask kind with
      | .severity => .ok { state := st, scalarQ := [], memoryQ := [], locals }
      | .terminate => .unsupported (simulationTaskTerminationMessage kind text)
      | .other => .unsupported s!"{kind}: {text}"

def CoreMemDesign.execStmtsFuel (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → List PStmt → CoreMemExec
  | 0, _ => .timeout
  | fuel + 1, [] => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, stmt :: rest => do
      let a ← E.execStmtFuel env elems st locals fuel stmt
      let b ← E.execStmtsFuel env elems a.state a.locals fuel rest
      .ok (CoreMemExec.append a b)

def CoreMemDesign.execLoopValuesFuel (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → List Int → PStmt → String → CoreMemExec
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, i :: rest, body, iterator => do
      let a ← E.execStmtFuel (env.bindVal iterator i) elems st locals fuel body
      let b ← E.execLoopValuesFuel env elems a.state a.locals fuel rest body iterator
      .ok (CoreMemExec.append a b)

end

/-! The executable memory route keeps the source-shaped loop evaluator exact
for INT-class constant expressions.  The proof-facing `execStmtFuel` above
retains the historical definition used by the SeqCycle lemmas. -/
mutual

def CoreMemDesign.execStmtFuelExact (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → PStmt → CoreMemExec
  | 0, _ => .timeout
  | fuel + 1, stmt@(.ifStmt cond yes no) => do
      let cv ← E.evalExprLocals env elems st (some 1) locals cond
      if cv.condTrue then E.execStmtFuelExact env elems st locals fuel yes
      else match no with
        | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
        | some s => E.execStmtFuelExact env elems st locals fuel s
  | fuel + 1, .block body => E.execStmtsFuelExact env elems st locals fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2Route env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execLoopValuesFuelExact env elems st locals fuel values body iterator
  | fuel + 1, .caseStmt subject items default? mode check => do
      let sv ← E.evalExprLocals env elems st none locals subject
      match check with
      | .none =>
          let selected ← coreMemSelectCase E env elems st sv mode items default?
          match selected with
          | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
          | some body => E.execStmtFuelExact env elems st locals fuel body
      | qualifier =>
          let n ← coreMemCaseHits E env elems st sv mode items
          if caseClaimOk qualifier default?.isSome n then
            let selected ← coreMemSelectCase E env elems st sv mode items default?
            match selected with
            | none => .ok { state := st, scalarQ := [], memoryQ := [], locals }
            | some body => E.execStmtFuelExact env elems st locals fuel body
          else .unsupported s!"12.5.3: {caseCheckName qualifier}"
  | fuel + 1, stmt => E.execStmtFuelAssign env elems st locals (fuel + 1) stmt

def CoreMemDesign.execStmtsFuelExact (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → List PStmt → CoreMemExec
  | 0, _ => .timeout
  | fuel + 1, [] => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, stmt :: rest => do
      let a ← E.execStmtFuelExact env elems st locals fuel stmt
      let b ← E.execStmtsFuelExact env elems a.state a.locals fuel rest
      .ok (CoreMemExec.append a b)

def CoreMemDesign.execLoopValuesFuelExact (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : Nat → List Int → PStmt → String → CoreMemExec
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok { state := st, scalarQ := [], memoryQ := [], locals }
  | fuel + 1, i :: rest, body, iterator => do
      let a ← E.execStmtFuelExact (env.bindVal iterator i) elems st locals fuel body
      let b ← E.execLoopValuesFuelExact env elems a.state a.locals fuel rest body iterator
      .ok (CoreMemExec.append a b)

end

def CoreMemDesign.execStmt (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (stmt : PStmt) : CoreMemExec :=
  E.execStmtFuel env elems st [] 4096 stmt

def CoreMemDesign.execStmtRoute (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (stmt : PStmt) : CoreMemExec :=
  if env.exactLoops then E.execStmtFuelExact env elems st [] 4096 stmt
  else E.execStmtFuelAssign env elems st [] 4096 stmt

def CoreMemDesign.execStmts (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (stmts : List PStmt) : CoreMemExec :=
  E.execStmtsFuelAssign env elems st [] 4096 stmts

def CoreMemDesign.execLoopValues (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (values : List Int) (body : PStmt) (iterator : String) : CoreMemExec :=
  E.execLoopValuesFuelAssign env elems st [] 4096 values body iterator

/-! ## Slots, scalar E commit, and memory commit -/

def CoreMemEdge.fires (p : CoreMemEdge) (before after : SvState) : Bool :=
  (match p.edge with
   | .posedge => isPosedge (before.bit0 p.clock) (after.bit0 p.clock)
   | .negedge => isNegedge (before.bit0 p.clock) (after.bit0 p.clock)) ||
    match p.reset with
    | none => false
    | some r => if p.resetHigh then
        isPosedge (before.bit0 r) (after.bit0 r)
      else
        isNegedge (before.bit0 r) (after.bit0 r)

/-- A retained edge or one-clock plain `always` event process fires across a
state change. Event lists use the same IEEE edge table as edge processes. -/
def CoreMemProc.firesIn (a b : SvState) : CoreMemProc → Bool
  | .edge q => q.fires a b
  | .event events _ => coreMemEventsFire a b events
  | _ => false

/-! IEEE 1800-2023 clause 28 primitive truth tables reuse the four-state
bitwise operators.  `buf` and `not` are the unary forms; `nand` and `nor` are
the complements of the corresponding `and` and `or` tables. -/
def CoreMemPrimitive.admittedOps : List String :=
  admittedPrimitiveOps

def CoreMemPrimitive.checkOp (op : String) : Res Unit :=
  if CoreMemPrimitive.admittedOps.contains op then
    .ok ()
  else
    .unsupported s!"28: primitive '{op}' truth table is not admitted"

def CoreMemPrimitive.evalBuf (a : LVec) : LVec :=
  -- IEEE 1800-2023 clause 28 gate tables treat a high-impedance input as
  -- unknown.  A continuous assignment preserves z, but a built-in gate does
  -- not, so keep this conversion local to the primitive truth-table case.
  ⟨a.bits.map fun bit => match bit with
    | .lz => .lx
    | other => other⟩

def CoreMemPrimitive.evalMany (op : BinOp) (inputs : List LVec) : Res LVec :=
  match inputs.map CoreMemPrimitive.evalBuf with
  | [] => .unsupported "28: primitive gate requires at least one input"
  | first :: rest => .ok (rest.foldl (fun acc input => evalBinOp op acc input) first)

def CoreMemPrimitive.evalOp (op : String) (inputs : List LVec) : Res LVec :=
  do
    let _ ← CoreMemPrimitive.checkOp op
    match op, inputs with
    | "buf", [a] => .ok (CoreMemPrimitive.evalBuf a)
    | "not", [a] => .ok (evalUnaryOp .bnot a)
    | "and", _ => CoreMemPrimitive.evalMany .land inputs
    | "or", _ => CoreMemPrimitive.evalMany .lor inputs
    | "xor", _ => CoreMemPrimitive.evalMany .xor inputs
    | "xnor", _ => do
        let value ← CoreMemPrimitive.evalMany .xor inputs
        .ok (evalUnaryOp .bnot value)
    | "nand", _ => do
        let value ← CoreMemPrimitive.evalMany .land inputs
        .ok (evalUnaryOp .bnot value)
    | "nor", _ => do
        let value ← CoreMemPrimitive.evalMany .lor inputs
        .ok (evalUnaryOp .bnot value)
    | _, _ => .unsupported s!"28: unsupported primitive '{op}' arity"

/-! A primitive terminal is scalar in clause 28.  Keep the check and the
truth-table application in one helper so every active settle route has the
same behavior.  The source-shaped symbolic extractor retains wider terminals
for a loud runtime refusal rather than resizing them into a made-up gate. -/
def CoreMemDesign.evalPrimitive (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (op : String) (target : PLhs) (inputs : List PExpr) :
    Res (CoreMemState × SvState) :=
  match target with
  | .ident name => do
      let width ← match E.scalarWidth? name with
        | some w => .ok w
        | none => .unsupported s!"28: primitive target '{name}' is undeclared"
      if width != 1 then
        .unsupported s!"28: primitive '{name}' has a non-scalar terminal"
      let values ← inputs.mapM (fun input => E.evalExprLocals env elems st none view input)
      if values.any (fun value => value.width != 1) then
        .unsupported s!"28: primitive '{name}' has a non-scalar terminal"
      let value ← CoreMemPrimitive.evalOp op values
      let st' := E.setScalarState st name value
      .ok (st', E.scalar.view st'.scalar)
  | _ => .unsupported s!"28: primitive '{op}' target is not a scalar identifier"

def CoreMemPrimitive.checkList : List CoreMemProc → Res Unit
  | [] => .ok ()
  | .primitive op _ _ :: rest => do
      let _ ← CoreMemPrimitive.checkOp op
      CoreMemPrimitive.checkList rest
  | _ :: rest => CoreMemPrimitive.checkList rest

/-! Verbatim pre-arrayBitSel definition retained for the conservativity audit. -/
def CoreMemDesign.settleAssignAtBeforeArrayBitSel (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) : List CoreMemProc →
    Res (CoreMemState × SvState)
  | [] => .ok (st, view)
  | .primitive op target inputs :: rest =>
      do
        let (st', view') ← E.evalPrimitive env elems st view op target inputs
        E.settleAssignAtBeforeArrayBitSel env elems st' view' (index + 1) rest
  | .assign target value :: rest => do
      match target with
      | .aggregateMember targetBase [] =>
          match value with
          | .aggregateMember sourceBase [] => do
              let st' ← E.copyAggregateRoot st targetBase sourceBase
              E.settleAssignAtBeforeArrayBitSel env elems st' view (index + 1) rest
          | _ => .unsupported "23.2.2: aggregate output connection source is not a whole aggregate"
      | .ident name =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: continuous target '{name}' is undeclared"
          let v ← E.evalScalarAssignAtView env elems st view (some width) index value
          let resolved := if E.resolvedNets.contains name then
              LVec.resolveDrivers [
                (SvState.lookup view name).getD (LVec.replicate width .lz), v]
            else v
          let st' := E.setScalarState st name resolved
          E.settleAssignAtBeforeArrayBitSel env elems st' (SvState.set view name resolved) (index + 1) rest
      | .bitSel name select =>
          let st' ← E.writeScalarBitAssign env elems st name select value
          let view' := E.scalar.view st'.scalar
          E.settleAssignAtBeforeArrayBitSel env elems st' view' (index + 1) rest
      | .partSel name msb lsb =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          if hi < lo || hi >= width then
            .unsupported "10.3: packed part-select bounds are outside the scalar target"
          else
            let w := hi - lo + 1
            let v ← E.evalScalarAssignAtView env elems st view (some w) index value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            let view' := E.scalar.view st'.scalar
            E.settleAssignAtBeforeArrayBitSel env elems st' view' (index + 1) rest
      | .arrayPart name [] .range msb lsb =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          if hi < lo || hi >= width then
            .unsupported "10.3: packed part-select bounds are outside the scalar target"
          else
            let w := hi - lo + 1
            let v ← E.evalScalarAssignAtView env elems st view (some w) index value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            let view' := E.scalar.view st'.scalar
            E.settleAssignAtBeforeArrayBitSel env elems st' view' (index + 1) rest
      | .arrayPart name [] mode base widthExpr =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let bv ← E.evalIndex env elems st base
          let wv ← E.evalIndex env elems st widthExpr
          let some b := bv.toNat? | .unsupported "10.3: indexed part-select base is unknown"
          let some w := wv.toNat? | .unsupported "10.3: indexed part-select width is unknown"
          if w == 0 then
            .unsupported "10.3: indexed part-select has zero width"
          else
            let bounds := match mode with
              | .up => if b + w - 1 < width then some (b, b + w - 1) else none
              | .down => if b + 1 >= w && b < width then some (b - w + 1, b) else none
              | .range => none
            match bounds with
            | none => .unsupported "10.3: indexed part-select bounds are outside the scalar target"
            | some (lo, _) =>
                let v ← E.evalScalarAssignAtView env elems st view (some w) index value
                match E.scalar.resolve name with
                | some x =>
                    let old := st.scalar x
                    let st' := E.setScalarState st name
                      (old.bits.insertAt lo (v.resizeU w))
                    let view' := E.scalar.view st'.scalar
                    E.settleAssignAtBeforeArrayBitSel env elems st' view' (index + 1) rest
                | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
      | .arrayElem target [] =>
          (match value with
           | .arrayElem source [] =>
               match E.copyMemoryAssign st target source with
               | .ok st' => E.settleAssignAtBeforeArrayBitSel env elems st' view (index + 1) rest
               | .timeout => .timeout
               | .unsupported msg => .unsupported msg
           | _ => .unsupported
               "23.3.3: unpacked port connection actual is not a whole array")
      | .arrayElem name [_] =>
          match E.memDecl? name with
          | none =>
              -- Slang uses `ArraySel` for a packed bit-select written with
              -- the source spelling `name[index]`.  When the declaration is
              -- scalar storage, this is the same packed target handled by
              -- the parser-native `.bitSel` arm above, not an unpacked
              -- memory target.  Preserve the source node and dispatch to the
              -- scalar four-state update instead of reporting a false §10.3
              -- undeclared-memory refusal.
              match E.scalarWidth? name with
              | some _ =>
                  let st' ← E.writeScalarBitAssign env elems st name (match target with
                    | .arrayElem _ [ix] => ix
                    | _ => .int 0) value
                  let view' := E.scalar.view st'.scalar
                  E.settleAssignAtBeforeArrayBitSel env elems st' view' (index + 1) rest
              | none => .unsupported s!"10.3: continuous memory target '{name}' is undeclared"
          | some md =>
              let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
              let st' ← E.writeMemoryAssign env elems st target md v
              E.settleAssignAtBeforeArrayBitSel env elems st' view (index + 1) rest
      | .concat _ => do
          let (lhs, width) ← E.scalarLhs2 env elems target
          let v ← E.evalScalarAssignAtView env elems st view (some width) index value
          let st' ← E.writeScalarLhs2 st lhs v
          E.settleAssignAtBeforeArrayBitSel env elems st' (E.scalar.view st'.scalar) (index + 1) rest
      | _ => .unsupported "10.3: packed or multi-rank continuous memory target is outside this slice"
  | .edge _ :: rest => E.settleAssignAtBeforeArrayBitSel env elems st view (index + 1) rest
  | .initial _ :: rest => E.settleAssignAtBeforeArrayBitSel env elems st view (index + 1) rest
  | .comb _ :: rest => E.settleAssignAtBeforeArrayBitSel env elems st view (index + 1) rest
  | .implicit _ :: rest => E.settleAssignAtBeforeArrayBitSel env elems st view (index + 1) rest
  | .event _ _ :: rest => E.settleAssignAtBeforeArrayBitSel env elems st view (index + 1) rest
  | .latch _ :: rest => E.settleAssignAtBeforeArrayBitSel env elems st view (index + 1) rest
  | .unsupported kind text :: _ =>
      .unsupported s!"{kind}: {text}"



def CoreMemDesign.settleAssignAtAssign (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) : List CoreMemProc →
    Res (CoreMemState × SvState)
  | [] => .ok (st, view)
  | .primitive op target inputs :: rest =>
      do
        let (st', view') ← E.evalPrimitive env elems st view op target inputs
        E.settleAssignAtAssign env elems st' view' (index + 1) rest
  | .assign target value :: rest => do
      let target := E.netArrayElemTarget? env target
      match target with
      | .aggregateMember targetBase [] =>
          match value with
          | .aggregateMember sourceBase [] => do
              let st' ← E.copyAggregateRoot st targetBase sourceBase
              E.settleAssignAtAssign env elems st' view (index + 1) rest
          | _ => .unsupported "23.2.2: aggregate output connection source is not a whole aggregate"
      | .ident name =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: continuous target '{name}' is undeclared"
          let v ← E.evalScalarAssignAtViewAssign env elems st view (some width) index value
          let resolved := if E.resolvedNets.contains name then
              LVec.resolveDrivers [
                (SvState.lookup view name).getD (LVec.replicate width .lz), v]
            else v
          let st' := E.setScalarState st name resolved
          E.settleAssignAtAssign env elems st' (SvState.set view name resolved) (index + 1) rest
      | .bitSel name select =>
          -- A bit-select, or an ELEMENT select of a multi-dimensional packed array
          -- (§7.4.5; the envelope's `BitSel` index is the element offset): the write
          -- window and the right-hand side's context width are `instLhs2`'s, the
          -- target lowering every route and E's procedural writes use (offset
          -- `index * ew`, width `ew`; a constant index outside the vector writes
          -- nothing, §11.5.1).
          let st' ← E.execScalarTarget env elems st (.bitSel name select) value
          let view' := E.scalar.view st'.scalar
          E.settleAssignAtAssign env elems st' view' (index + 1) rest
      | .arrayBitSel name [arrayIndex] bitIndex =>
          match E.memDecl? name with
          | none => .unsupported s!"10.3: continuous memory target '{name}' is undeclared"
          | some md => do
              let arrayValue ← E.evalExpr env elems st (some md.shape.elemWidth)
                (.arrayElem name [arrayIndex])
              let bit ← E.evalIndex env elems st bitIndex
              let some position := bit.toNat? | E.settleAssignAtAssign env elems st view (index + 1) rest
              if position >= md.shape.elemWidth then
                E.settleAssignAtAssign env elems st view (index + 1) rest
              else
                let rhs ← E.evalScalarAssignAtViewAssign env elems st view (some 1) index value
                let updated := arrayValue.insertAt position rhs
                let target := PLhs.arrayElem name [arrayIndex]
                let st' ← E.writeMemoryAssign env elems st target md updated
                E.settleAssignAtAssign env elems st' view (index + 1) rest
      | .partSel name msb lsb =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          if hi < lo || hi >= width then
            .unsupported "10.3: packed part-select bounds are outside the scalar target"
          else
            let w := hi - lo + 1
            let v ← E.evalScalarAssignAtViewAssign env elems st view (some w) index value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            let view' := E.scalar.view st'.scalar
            E.settleAssignAtAssign env elems st' view' (index + 1) rest
      | .arrayPart name [] mode base widthExpr =>
          -- Use the declared-range assignment-left geometry for continuous
          -- port drivers, including indexed +:, -:, and constant ranges.
          let st' ← E.execScalarTarget env elems st target value
          let view' := E.scalar.view st'.scalar
          E.settleAssignAtAssign env elems st' view' (index + 1) rest
      | .arrayElem target [] =>
          (match value with
           | .arrayElem source [] =>
               match E.copyMemoryAssign st target source with
               | .ok st' => E.settleAssignAtAssign env elems st' view (index + 1) rest
               | .timeout => .timeout
               | .unsupported msg => .unsupported msg
           | _ => .unsupported
               "23.3.3: unpacked port connection actual is not a whole array")
      | .arrayElem name [_] =>
          match E.memDecl? name with
          | none =>
              -- On scalar storage the envelope's one-index `ArraySel` is an
              -- element select of a packed array whose index is the RAW
              -- declared label (§7.4.2, §7.4.5; the extractor emits it where
              -- the label is not the element offset, e.g. a parameter-based
              -- range `[LO+1:LO]`).  Its window is `instLhs2`'s
              -- `arrayElemTarget`, the select-path lowering every route uses:
              -- each label normalized by its dimension's declared range, the
              -- right-hand side evaluated at the element width, a label
              -- outside its dimension the zero-width no-op window (§11.5.1).
              match E.scalarWidth? name with
              | some _ =>
                  let st' ← E.execScalarTarget env elems st target value
                  let view' := E.scalar.view st'.scalar
                  E.settleAssignAtAssign env elems st' view' (index + 1) rest
              | none => .unsupported s!"10.3: continuous memory target '{name}' is undeclared"
          | some md =>
              let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
              let st' ← E.writeMemoryAssign env elems st target md v
              E.settleAssignAtAssign env elems st' view (index + 1) rest
      | .concat _ => do
          let (lhs, width) ← E.scalarLhs2 env elems target
          let v ← E.evalScalarAssignAtViewAssign env elems st view (some width) index value
          let st' ← E.writeScalarLhs2 st lhs v
          E.settleAssignAtAssign env elems st' (E.scalar.view st'.scalar) (index + 1) rest
      | _ => .unsupported "10.3: packed or multi-rank continuous memory target is outside this slice"
  | .edge _ :: rest => E.settleAssignAtAssign env elems st view (index + 1) rest
  | .initial _ :: rest => E.settleAssignAtAssign env elems st view (index + 1) rest
  | .comb _ :: rest => E.settleAssignAtAssign env elems st view (index + 1) rest
  | .implicit _ :: rest => E.settleAssignAtAssign env elems st view (index + 1) rest
  | .event _ _ :: rest => E.settleAssignAtAssign env elems st view (index + 1) rest
  | .latch _ :: rest => E.settleAssignAtAssign env elems st view (index + 1) rest
  | .unsupported kind text :: _ =>
      .unsupported s!"{kind}: {text}"

def CoreMemDesign.settleAssignAt (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) : List CoreMemProc →
    Res (CoreMemState × SvState)
  | [] => .ok (st, view)
  | .primitive op target inputs :: rest =>
      do
        let (st', view') ← E.evalPrimitive env elems st view op target inputs
        E.settleAssignAt env elems st' view' (index + 1) rest
  | .assign target value :: rest => do
      let target := E.netArrayElemTarget? env target
      match target with
      | .aggregateMember targetBase [] =>
          match value with
          | .aggregateMember sourceBase [] => do
              let st' ← E.copyAggregateRoot st targetBase sourceBase
              E.settleAssignAt env elems st' view (index + 1) rest
          | _ => .unsupported "23.2.2: aggregate output connection source is not a whole aggregate"
      | .ident name =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: continuous target '{name}' is undeclared"
          let v ← E.evalScalarAssignAtView env elems st view (some width) index value
          let resolved := if E.resolvedNets.contains name then
              LVec.resolveDrivers [
                (SvState.lookup view name).getD (LVec.replicate width .lz), v]
            else v
          let st' := E.setScalarState st name resolved
          E.settleAssignAt env elems st' (SvState.set view name resolved) (index + 1) rest
      | .bitSel name select =>
          -- A bit-select, or an ELEMENT select of a multi-dimensional packed array
          -- (§7.4.5; the envelope's `BitSel` index is the element offset): the write
          -- window and the right-hand side's context width are `instLhs2`'s, the
          -- target lowering every route and E's procedural writes use (offset
          -- `index * ew`, width `ew`; a constant index outside the vector writes
          -- nothing, §11.5.1).
          let st' ← E.execScalarTarget env elems st (.bitSel name select) value
          let view' := E.scalar.view st'.scalar
          E.settleAssignAt env elems st' view' (index + 1) rest
      | .arrayBitSel name [arrayIndex] bitIndex =>
          match E.memDecl? name with
          | none => .unsupported s!"10.3: continuous memory target '{name}' is undeclared"
          | some md => do
              let arrayValue ← E.evalExpr env elems st (some md.shape.elemWidth)
                (.arrayElem name [arrayIndex])
              let bit ← E.evalIndex env elems st bitIndex
              let some position := bit.toNat? | E.settleAssignAt env elems st view (index + 1) rest
              if position >= md.shape.elemWidth then
                E.settleAssignAt env elems st view (index + 1) rest
              else
                let rhs ← E.evalScalarAssignAtView env elems st view (some 1) index value
                let updated := arrayValue.insertAt position rhs
                let target := PLhs.arrayElem name [arrayIndex]
                let st' ← E.writeMemoryAssign env elems st target md updated
                E.settleAssignAt env elems st' view (index + 1) rest
      | .partSel name msb lsb =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          if hi < lo || hi >= width then
            .unsupported "10.3: packed part-select bounds are outside the scalar target"
          else
            let w := hi - lo + 1
            let v ← E.evalScalarAssignAtView env elems st view (some w) index value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            let view' := E.scalar.view st'.scalar
            E.settleAssignAt env elems st' view' (index + 1) rest
      | .arrayPart name [] mode base widthExpr =>
          let st' ← E.execScalarTarget env elems st target value
          let view' := E.scalar.view st'.scalar
          E.settleAssignAt env elems st' view' (index + 1) rest
      | .arrayElem target [] =>
          (match value with
           | .arrayElem source [] =>
               match E.copyMemoryAssign st target source with
               | .ok st' => E.settleAssignAt env elems st' view (index + 1) rest
               | .timeout => .timeout
               | .unsupported msg => .unsupported msg
           | _ => .unsupported
               "23.3.3: unpacked port connection actual is not a whole array")
      | .arrayElem name [_] =>
          match E.memDecl? name with
          | none =>
              match E.netArrayElemIdent? env name (match target with
                | .arrayElem _ indices => indices
                | _ => []) with
              | some element =>
                  let width ← match E.scalarWidth? element with
                    | some w => .ok w
                    | none => .unsupported s!"10.3: continuous target '{element}' is undeclared"
                  let v ← E.evalScalarAssignAtView env elems st view (some width) index value
                  let resolved := if E.resolvedNets.contains element then
                      LVec.resolveDrivers [
                        (SvState.lookup view element).getD (LVec.replicate width .lz), v]
                    else v
                  let st' := E.setScalarState st element resolved
                  E.settleAssignAtAssign env elems st' (SvState.set view element resolved)
                    (index + 1) rest
              | none =>
              -- On scalar storage the envelope's one-index `ArraySel` is an
              -- element select of a packed array whose index is the RAW
              -- declared label (§7.4.2, §7.4.5; the extractor emits it where
              -- the label is not the element offset, e.g. a parameter-based
              -- range `[LO+1:LO]`).  Its window is `instLhs2`'s
              -- `arrayElemTarget`, the select-path lowering every route uses:
              -- each label normalized by its dimension's declared range, the
              -- right-hand side evaluated at the element width, a label
              -- outside its dimension the zero-width no-op window (§11.5.1).
                  match E.scalarWidth? name with
                  | some _ =>
                      let st' ← E.execScalarTarget env elems st target value
                      let view' := E.scalar.view st'.scalar
                      E.settleAssignAt env elems st' view' (index + 1) rest
                  | none => .unsupported s!"10.3: continuous memory target '{name}' is undeclared"
          | some md =>
              let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
              let st' ← E.writeMemoryAssign env elems st target md v
              E.settleAssignAt env elems st' view (index + 1) rest
      | .concat _ => do
          let (lhs, width) ← E.scalarLhs2 env elems target
          let v ← E.evalScalarAssignAtView env elems st view (some width) index value
          let st' ← E.writeScalarLhs2 st lhs v
          E.settleAssignAt env elems st' (E.scalar.view st'.scalar) (index + 1) rest
      | _ => .unsupported "10.3: packed or multi-rank continuous memory target is outside this slice"
  | .edge _ :: rest => E.settleAssignAt env elems st view (index + 1) rest
  | .initial _ :: rest => E.settleAssignAt env elems st view (index + 1) rest
  | .comb _ :: rest => E.settleAssignAt env elems st view (index + 1) rest
  | .implicit _ :: rest => E.settleAssignAt env elems st view (index + 1) rest
  | .event _ _ :: rest => E.settleAssignAt env elems st view (index + 1) rest
  | .latch _ :: rest => E.settleAssignAt env elems st view (index + 1) rest
  | .unsupported kind text :: _ =>
      .unsupported s!"{kind}: {text}"

/-! The new array-bit-select arm is conservative for every process list that
    does not contain such a target.  This compares the published definition
    with the verbatim pre-arrayBitSel evaluator above, rather than proving a
    wrapper around the new evaluator. -/
def CoreMemProc.noArrayBitSelTarget : CoreMemProc → Prop
  | .assign (.arrayBitSel _ _ _) _ => False
  | _ => True

def CoreMemProc.noArrayBitSelTargets : List CoreMemProc → Prop
  | [] => True
  | p :: rest => CoreMemProc.noArrayBitSelTarget p ∧
      CoreMemProc.noArrayBitSelTargets rest

/-! `settleAssignAt` before 2026-12-01, retained VERBATIM (its own recursion renamed to
`settleAssignAtV0`, nothing else): its `BitSel` arm and its scalar one-index `ArraySel` arm call
the unchanged old `writeScalarBitAssign`.  Nothing in the semantics calls it. -/
def CoreMemDesign.settleAssignAtV0 (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) : List CoreMemProc →
    Res (CoreMemState × SvState)
  | [] => .ok (st, view)
  | .primitive op target inputs :: rest =>
      do
        let (st', view') ← E.evalPrimitive env elems st view op target inputs
        E.settleAssignAtV0 env elems st' view' (index + 1) rest
  | .assign target value :: rest => do
      match target with
      | .aggregateMember targetBase [] =>
          match value with
          | .aggregateMember sourceBase [] => do
              let st' ← E.copyAggregateRoot st targetBase sourceBase
              E.settleAssignAtV0 env elems st' view (index + 1) rest
          | _ => .unsupported "23.2.2: aggregate output connection source is not a whole aggregate"
      | .ident name =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: continuous target '{name}' is undeclared"
          let v ← E.evalScalarAssignAtView env elems st view (some width) index value
          let resolved := if E.resolvedNets.contains name then
              LVec.resolveDrivers [
                (SvState.lookup view name).getD (LVec.replicate width .lz), v]
            else v
          let st' := E.setScalarState st name resolved
          E.settleAssignAtV0 env elems st' (SvState.set view name resolved) (index + 1) rest
      | .bitSel name select =>
          let st' ← E.writeScalarBitAssign env elems st name select value
          let view' := E.scalar.view st'.scalar
          E.settleAssignAtV0 env elems st' view' (index + 1) rest
      | .arrayBitSel name [arrayIndex] bitIndex =>
          match E.memDecl? name with
          | none => .unsupported s!"10.3: continuous memory target '{name}' is undeclared"
          | some md => do
              let arrayValue ← E.evalExpr env elems st (some md.shape.elemWidth)
                (.arrayElem name [arrayIndex])
              let bit ← E.evalIndex env elems st bitIndex
              let some position := bit.toNat? | E.settleAssignAtV0 env elems st view (index + 1) rest
              if position >= md.shape.elemWidth then
                E.settleAssignAtV0 env elems st view (index + 1) rest
              else
                let rhs ← E.evalScalarAssignAtView env elems st view (some 1) index value
                let updated := arrayValue.insertAt position rhs
                let target := PLhs.arrayElem name [arrayIndex]
                let st' ← E.writeMemoryAssign env elems st target md updated
                E.settleAssignAtV0 env elems st' view (index + 1) rest
      | .partSel name msb lsb =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          if hi < lo || hi >= width then
            .unsupported "10.3: packed part-select bounds are outside the scalar target"
          else
            let w := hi - lo + 1
            let v ← E.evalScalarAssignAtView env elems st view (some w) index value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            let view' := E.scalar.view st'.scalar
            E.settleAssignAtV0 env elems st' view' (index + 1) rest
      | .arrayPart name [] .range msb lsb =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let hi ← E.evalIndex env elems st msb
          let lo ← E.evalIndex env elems st lsb
          let some hi := hi.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          let some lo := lo.toNat? | .unsupported "10.3: packed part-select bound is unknown"
          if hi < lo || hi >= width then
            .unsupported "10.3: packed part-select bounds are outside the scalar target"
          else
            let w := hi - lo + 1
            let v ← E.evalScalarAssignAtView env elems st view (some w) index value
            let st' ← E.writeScalarPartAssign env elems st name msb lsb v
            let view' := E.scalar.view st'.scalar
            E.settleAssignAtV0 env elems st' view' (index + 1) rest
      | .arrayPart name [] mode base widthExpr =>
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
          let bv ← E.evalIndex env elems st base
          let wv ← E.evalIndex env elems st widthExpr
          let some b := bv.toNat? | .unsupported "10.3: indexed part-select base is unknown"
          let some w := wv.toNat? | .unsupported "10.3: indexed part-select width is unknown"
          if w == 0 then
            .unsupported "10.3: indexed part-select has zero width"
          else
            let bounds := match mode with
              | .up => if b + w - 1 < width then some (b, b + w - 1) else none
              | .down => if b + 1 >= w && b < width then some (b - w + 1, b) else none
              | .range => none
            match bounds with
            | none => .unsupported "10.3: indexed part-select bounds are outside the scalar target"
            | some (lo, _) =>
                let v ← E.evalScalarAssignAtView env elems st view (some w) index value
                match E.scalar.resolve name with
                | some x =>
                    let old := st.scalar x
                    let st' := E.setScalarState st name
                      (old.bits.insertAt lo (v.resizeU w))
                    let view' := E.scalar.view st'.scalar
                    E.settleAssignAtV0 env elems st' view' (index + 1) rest
                | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
      | .arrayElem target [] =>
          (match value with
           | .arrayElem source [] =>
               match E.copyMemoryAssign st target source with
               | .ok st' => E.settleAssignAtV0 env elems st' view (index + 1) rest
               | .timeout => .timeout
               | .unsupported msg => .unsupported msg
           | _ => .unsupported
               "23.3.3: unpacked port connection actual is not a whole array")
      | .arrayElem name [_] =>
          match E.memDecl? name with
          | none =>
              -- Slang uses `ArraySel` for a packed bit-select written with
              -- the source spelling `name[index]`.  When the declaration is
              -- scalar storage, this is the same packed target handled by
              -- the parser-native `.bitSel` arm above, not an unpacked
              -- memory target.  Preserve the source node and dispatch to the
              -- scalar four-state update instead of reporting a false §10.3
              -- undeclared-memory refusal.
              match E.scalarWidth? name with
              | some _ =>
                  let st' ← E.writeScalarBitAssign env elems st name (match target with
                    | .arrayElem _ [ix] => ix
                    | _ => .int 0) value
                  let view' := E.scalar.view st'.scalar
                  E.settleAssignAtV0 env elems st' view' (index + 1) rest
              | none => .unsupported s!"10.3: continuous memory target '{name}' is undeclared"
          | some md =>
              let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
              let st' ← E.writeMemoryAssign env elems st target md v
              E.settleAssignAtV0 env elems st' view (index + 1) rest
      | .concat _ => do
          let (lhs, width) ← E.scalarLhs2 env elems target
          let v ← E.evalScalarAssignAtView env elems st view (some width) index value
          let st' ← E.writeScalarLhs2 st lhs v
          E.settleAssignAtV0 env elems st' (E.scalar.view st'.scalar) (index + 1) rest
      | _ => .unsupported "10.3: packed or multi-rank continuous memory target is outside this slice"
  | .edge _ :: rest => E.settleAssignAtV0 env elems st view (index + 1) rest
  | .initial _ :: rest => E.settleAssignAtV0 env elems st view (index + 1) rest
  | .comb _ :: rest => E.settleAssignAtV0 env elems st view (index + 1) rest
  | .implicit _ :: rest => E.settleAssignAtV0 env elems st view (index + 1) rest
  | .event _ _ :: rest => E.settleAssignAtV0 env elems st view (index + 1) rest
  | .latch _ :: rest => E.settleAssignAtV0 env elems st view (index + 1) rest
  | .unsupported kind text :: _ =>
      .unsupported s!"{kind}: {text}"

/-- The theorem `settleAssignAt_eq_beforeArrayBitSel` had before 2026-12-01, now about the
retained previous definition `settleAssignAtV0` (statement and proof as they were, with
`settleAssignAt` read as `settleAssignAtV0`): the arrayBitSel arm is the only difference
between the previous settle pass and the pre-arrayBitSel one. -/
theorem CoreMemDesign.settleAssignAtV0_eq_beforeArrayBitSel
    (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) (procs : List CoreMemProc)
    (h : CoreMemProc.noArrayBitSelTargets procs) :
    E.settleAssignAtV0 env elems st view index procs =
      E.settleAssignAtBeforeArrayBitSel env elems st view index procs := by
  induction procs generalizing st view index with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | edge q =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | assign target value =>
          cases target with
          | ident name =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | bitSel name select =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | partSel name msb lsb =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | concat parts =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | arrayElem name indices =>
              cases indices with
              | nil =>
                  simp_all [CoreMemProc.noArrayBitSelTargets,
                    CoreMemProc.noArrayBitSelTarget,
                    CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                    CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | cons first tail =>
                  cases tail with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons second more =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | arrayBitSel name indices bit =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | arrayPart name indices mode a b =>
              cases mode with
              | range =>
                  cases indices with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons first tail =>
                      cases tail with
                      | nil =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                      | cons second more =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | up =>
                  cases indices with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons first tail =>
                      cases tail with
                      | nil =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                      | cons second more =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | down =>
                  cases indices with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons first tail =>
                      cases tail with
                      | nil =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                      | cons second more =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | aggregateMember base path =>
              cases path with
              | nil =>
                  simp_all [CoreMemProc.noArrayBitSelTargets,
                    CoreMemProc.noArrayBitSelTarget,
                    CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                    CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | cons first tail =>
                  simp_all [CoreMemProc.noArrayBitSelTargets,
                    CoreMemProc.noArrayBitSelTarget,
                    CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
                    CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | primitive op target inputs =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | initial body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | comb body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | implicit body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | event events body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | latch body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | unsupported kind text =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.execScalarArrayPartV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]

/-! ## Conservativity of the element-write fix (2026-12-01)

`settleAssignAt`'s `BitSel` arm and its scalar one-index `ArraySel` arm now write through
`execScalarTarget`, i.e. the window of `instLhs2`; before, both called `writeScalarBitAssign`,
which is unchanged.  The previous `settleAssignAt` is retained verbatim as `settleAssignAtV0`.
What is proved, on those definitions:

* `execScalarTarget_bitSel_window` / `writeScalarBitAssign_bit`: the exact behaviour of each
  side for a constant non-negative index `i` — the new write puts the right-hand side,
  evaluated at the element width `ew` and resized to it, at bit offset `i * ew`; the old one
  puts the right-hand side evaluated at width 1, unresized, at bit `i`, and only when
  `i < width`.  They differ exactly through `ew` (offset, window width, context width) and
  through a right-hand side whose width-1 value is not one bit wide.
* `execScalarTarget_bitSel_past_width` and `execScalarTarget_bitSel_neg`: a constant index
  past the vector or negative writes no bit (the target's own bits are stored back), as the
  old write wrote nothing there (§11.5.1).
* `execScalarTarget_bitSel_eq_old`: equal when the element width is 1, the index is a constant
  in range (`i < width`, `i < 2^31`) and the right-hand side's width-1 value is one bit wide;
  `execScalarTarget_arrayElem_eq_old`: the same for the `ArraySel` arm on a zero-based
  descending one-dimensional vector (the only declaration where its raw label IS the bit).
* `settleAssignAt_eq_V0`: the whole settle pass is the old one on every process list whose
  element writes agree target by target; `settleAssignAt_eq_V0_of_noSelectTarget`: in
  particular on every process list without a `BitSel` target or a scalar one-index `ArraySel`
  target; `settleAssignAt_eq_V0_of_unit`: where every element width is 1. -/

private theorem elemWrite_ofInt32_toNat? {i : Int} (h0 : 0 ≤ i) (h1 : i < 2 ^ 31) :
    (LVec.ofInt 32 i).toNat? = some i.toNat := by
  have h : (2 : Int) ^ 32 = 4294967296 := by decide
  have h' : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have he : i.emod ((2 : Int) ^ 32) = i := by
    rw [h]
    exact Int.emod_eq_of_lt h0 (by omega)
  rw [LVec.ofInt, he, LVec.toNat?_ofNat, h']
  congr 1
  apply Nat.mod_eq_of_lt
  omega

/-- A constant index below `2^31` reads back as itself through `evalIndex`'s 32-bit vector,
signed or unsigned. -/
private theorem elemWrite_position {index : PExpr} {i : Int} (h0 : 0 ≤ i) (h1 : i < 2 ^ 31) :
    (if index.signedCast then (LVec.ofInt 32 i).toInt?
      else (LVec.ofInt 32 i).toNat?.map Int.ofNat) = some i := by
  have hn := elemWrite_ofInt32_toNat? h0 h1
  have hw : (LVec.ofInt 32 i).width = 32 := by simp [LVec.ofInt]
  have h31 : (2 : Int) ^ 31 = 2147483648 := by decide
  split
  · simp only [LVec.toInt?, hn, hw]
    have : i.toNat < 2 ^ (32 - 1) := by
      have : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
      rw [this]; omega
    simp [this, Int.toNat_of_nonneg h0]
  · simp [hn, Int.toNat_of_nonneg h0]

/-- The new continuous `BitSel` write, exactly: the window `instLhs2` gives (offset
`i * ew`, width `ew`), the right-hand side evaluated at width `ew`. -/
theorem CoreMemDesign.execScalarTarget_bitSel_window (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String) (index value : PExpr)
    {ew : Nat} {i : Int} {x : VarId}
    (hew : elems.lookup name = some ew) (hi : evalInt env index = .ok i) (hi0 : 0 ≤ i)
    (hres : E.scalar.resolve name = some x) :
    E.execScalarTarget env elems st (.bitSel name index) value =
      (E.evalExpr env elems st (some ew) value >>= fun v =>
        .ok (E.setScalarState st name ((st.scalar x).bits.insertAt (i.toNat * ew) (v.resizeU ew)))) := by
  have hlhs : instLhs2 env elems (.bitSel name index) = .ok (.slice name (i.toNat * ew) ew, ew) := by
    simp [instLhs2, instLhsLeaf2, hew, hi, hi0]
  simp only [CoreMemDesign.execScalarTarget, CoreMemDesign.scalarLhs2, hlhs, Res.ok_bind]
  cases E.evalExpr env elems st (some ew) value with
  | ok v => simp [CoreMemDesign.writeScalarLhs2, resolveLhs2, hres]
  | timeout => rfl
  | unsupported m => rfl

/-- The old continuous `BitSel` write, exactly: the right-hand side evaluated at width 1 and
inserted unresized at bit `i`, when `i` is below the whole vector's width. -/
theorem CoreMemDesign.writeScalarBitAssign_bit (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String) (index value : PExpr)
    {w : Nat} {i : Int} {x : VarId}
    (hw : E.scalarWidth? name = some w) (hi : evalInt env index = .ok i) (hi0 : 0 ≤ i)
    (hi32 : i < 2 ^ 31) (hres : E.scalar.resolve name = some x) :
    E.writeScalarBitAssign env elems st name index value =
      (E.evalExpr env elems st (some 1) value >>= fun vv =>
        if i < (w : Int) then .ok (E.setScalarState st name ((st.scalar x).bits.insertAt i.toNat vv))
        else .ok st) := by
  have hidx : E.evalIndex env elems st index = .ok (LVec.ofInt 32 i) := by
    simp [CoreMemDesign.evalIndex, CoreMemDesign.evalIndexLocals, hi]
  have hpos := elemWrite_position (index := index) hi0 hi32
  simp only [CoreMemDesign.writeScalarBitAssign, hw, hidx, Res.ok_bind]
  cases E.evalExpr env elems st (some 1) value with
  | ok vv =>
      simp only [Res.ok_bind, hres, hpos]
      by_cases hlt : i < (w : Int) <;> simp [hlt, hi0]
  | timeout => rfl
  | unsupported m => rfl

/-- Writing at an offset at or past a vector's width changes no bit (`LVec.insertAt` drops
every bit beyond the width). -/
theorem elemWrite_insertAt_of_width_le {v : LVec} {lo : Nat} (part : LVec) (h : v.width ≤ lo) :
    v.insertAt lo part = v := by
  cases v with
  | mk bits =>
      simp only [LVec.insertAt, LVec.width] at h ⊢
      congr 1
      apply Array.ext
      · simp
      · intro j hj1 _
        have hlt : j < bits.size := by simpa using hj1
        have hn : ¬ (lo ≤ j ∧ j < lo + part.bits.size) := fun hc => by omega
        simp only [Array.getElem_ofFn]
        simp [hn, hlt]

/-- **A constant index past the vector**: the new continuous `BitSel` write stores the
target's own bits back (no bit changes), after evaluating the right-hand side. -/
theorem CoreMemDesign.execScalarTarget_bitSel_past_width (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String) (index value : PExpr)
    {ew : Nat} {i : Int} {x : VarId}
    (hew : elems.lookup name = some ew) (hi : evalInt env index = .ok i) (hi0 : 0 ≤ i)
    (hres : E.scalar.resolve name = some x)
    (hpast : (st.scalar x).bits.width ≤ i.toNat * ew) :
    E.execScalarTarget env elems st (.bitSel name index) value =
      (E.evalExpr env elems st (some ew) value >>= fun _ =>
        .ok (E.setScalarState st name (st.scalar x).bits)) := by
  rw [E.execScalarTarget_bitSel_window env elems st name index value hew hi hi0 hres]
  simp only [elemWrite_insertAt_of_width_le _ hpast]

/-- **A negative constant index**: the new continuous `BitSel` write writes no bit either
(`instLhs2`'s zero-width window; the target's own bits are stored back), after evaluating
the right-hand side; the old write wrote nothing there. -/
theorem CoreMemDesign.execScalarTarget_bitSel_neg (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String) (index value : PExpr)
    {ew : Nat} {i : Int} {x : VarId}
    (hew : elems.lookup name = some ew) (hi : evalInt env index = .ok i) (hneg : i < 0)
    (hres : E.scalar.resolve name = some x) :
    E.execScalarTarget env elems st (.bitSel name index) value =
      (E.evalExpr env elems st (some ew) value >>= fun _ =>
        .ok (E.setScalarState st name (st.scalar x).bits)) := by
  have hlhs : instLhs2 env elems (.bitSel name index) = .ok (.slice name 0 0, ew) := by
    simp [instLhs2, instLhsLeaf2, hew, hi, show ¬ (0 ≤ i) by omega]
  simp only [CoreMemDesign.execScalarTarget, CoreMemDesign.scalarLhs2, hlhs, Res.ok_bind]
  cases E.evalExpr env elems st (some ew) value with
  | ok v =>
      simp [CoreMemDesign.writeScalarLhs2, resolveLhs2, hres, LVec.insertAt_resizeU_zero]
  | timeout => rfl
  | unsupported m => rfl

/-- **Agreement where the element width is 1**: for a constant in-range index and a
right-hand side whose width-1 value is one bit wide, the new continuous `BitSel` write IS
the old one. -/
theorem CoreMemDesign.execScalarTarget_bitSel_eq_old (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String) (index value : PExpr)
    {w : Nat} {i : Int} {x : VarId}
    (hew : elems.lookup name = some 1) (hw : E.scalarWidth? name = some w)
    (hres : E.scalar.resolve name = some x)
    (hi : evalInt env index = .ok i) (hi0 : 0 ≤ i) (hiw : i < (w : Int)) (hi32 : i < 2 ^ 31)
    (hv : ∀ v, E.evalExpr env elems st (some 1) value = .ok v → v.width = 1) :
    E.execScalarTarget env elems st (.bitSel name index) value =
      E.writeScalarBitAssign env elems st name index value := by
  rw [E.execScalarTarget_bitSel_window env elems st name index value hew hi hi0 hres,
    E.writeScalarBitAssign_bit env elems st name index value hw hi hi0 hi32 hres]
  cases hval : E.evalExpr env elems st (some 1) value with
  | ok v =>
      have h1 : v.width = 1 := hv v hval
      simp [hiw, LVec.resizeU_of_width h1]
  | timeout => rfl
  | unsupported m => rfl

/-- **Agreement of the `ArraySel` arm where its raw label is the bit**: on a zero-based
descending one-dimensional vector (`[l:0]`), for a constant label in range and a
right-hand side whose width-1 value is one bit wide, the new scalar `ArraySel` write IS the
old `writeScalarBitAssign`. -/
theorem CoreMemDesign.execScalarTarget_arrayElem_eq_old (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (name : String) (ix value : PExpr)
    {w : Nat} {l i : Int} {x : VarId}
    (hdims : env.dims.lookup name = some [(l, 0)]) (hl : 0 ≤ l)
    (hw : E.scalarWidth? name = some w) (hres : E.scalar.resolve name = some x)
    (hi : evalInt env ix = .ok i) (hi0 : 0 ≤ i) (hil : i ≤ l) (hiw : i < (w : Int))
    (hi32 : i < 2 ^ 31)
    (hv : ∀ v, E.evalExpr env elems st (some 1) value = .ok v → v.width = 1) :
    E.execScalarTarget env elems st (.arrayElem name [ix]) value =
      E.writeScalarBitAssign env elems st name ix value := by
  have hcnt : i < ((dimCount l 0 : Nat) : Int) := by
    have hn : (((l - 0).natAbs : Nat) : Int) = l := by
      rw [Int.sub_zero]; exact Int.natAbs_of_nonneg hl
    simp only [dimCount]
    omega
  have hwin : arrayElemWindow env name [ix] = .ok (i, 1, true) := by
    simp [arrayElemWindow, arrayDims, hdims, walkIndices, hi, labelOffset, hl, dimsStride,
      hi0, hcnt, bind, Except.bind]
  have hlhs : instLhs2 env elems (.arrayElem name [ix]) = .ok (.slice name i.toNat 1, 1) := by
    simp [instLhs2, instLhsLeaf2, arrayElemTarget, hwin]
  rw [E.writeScalarBitAssign_bit env elems st name ix value hw hi hi0 hi32 hres]
  simp only [CoreMemDesign.execScalarTarget, CoreMemDesign.scalarLhs2, hlhs, Res.ok_bind]
  cases hval : E.evalExpr env elems st (some 1) value with
  | ok v =>
      have h1 : v.width = 1 := hv v hval
      simp [CoreMemDesign.writeScalarLhs2, resolveLhs2, hres, hiw, LVec.resizeU_of_width h1]
  | timeout => rfl
  | unsupported m => rfl

/-- The per-target agreement the settle pass needs: each continuous `BitSel` write and each
scalar one-index `ArraySel` write of the process equals the old write, in every state.
Every other process is unaffected by the fix. -/
def CoreMemProc.elemWriteAgrees (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) : CoreMemProc → Prop
  | .assign (.bitSel name index) value => ∀ st,
      E.execScalarTarget env elems st (.bitSel name index) value =
        E.writeScalarBitAssign env elems st name index value
  | .assign (.arrayElem name [ix]) value =>
      E.netArrayElemIdent? env name [ix] = none ∧
        (E.memDecl? name = none → ∀ st,
          E.execScalarTarget env elems st (.arrayElem name [ix]) value =
            E.writeScalarBitAssign env elems st name ix value)
  | .assign (.arrayPart name [] mode base widthExpr) value =>
      ∀ st view index rest,
        E.settleAssignAt env elems st view index
            (.assign (.arrayPart name [] mode base widthExpr) value :: rest) =
          E.settleAssignAtV0 env elems st view index
            (.assign (.arrayPart name [] mode base widthExpr) value :: rest)
  | _ => True

/-- **The settle pass is the old one wherever the element writes agree.** -/
theorem CoreMemDesign.settleAssignAt_eq_V0
    (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) (procs : List CoreMemProc)
    (h : ∀ p ∈ procs, CoreMemProc.elemWriteAgrees E env elems p) :
    E.settleAssignAt env elems st view index procs =
      E.settleAssignAtV0 env elems st view index procs := by
  induction procs generalizing st view index with
  | nil => rfl
  | cons p rest ih =>
      have hp : CoreMemProc.elemWriteAgrees E env elems p := h p (by simp)
      have hr : ∀ q ∈ rest, CoreMemProc.elemWriteAgrees E env elems q :=
        fun q hq => h q (by simp [hq])
      replace ih := fun st view index => ih st view index hr
      cases p with
      | assign target value =>
          cases target with
          | bitSel name select =>
              have hp' : ∀ st, E.execScalarTarget env elems st (.bitSel name select) value =
                  E.writeScalarBitAssign env elems st name select value := hp
              simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, hp', ih]
          | arrayElem name indices =>
              match indices, hp with
              | [], _ =>
                  cases hm : E.memDecl? name <;>
                    simp [CoreMemDesign.netArrayElemTarget?, CoreMemDesign.settleAssignAt,
                      CoreMemDesign.settleAssignAtV0, ih, hm]
              | [ix], hp =>
                  have hnorm : E.netArrayElemIdent? env name [ix] = none := hp.1
                  have hp' : E.memDecl? name = none → ∀ st,
                      E.execScalarTarget env elems st (.arrayElem name [ix]) value =
                        E.writeScalarBitAssign env elems st name ix value := hp.2
                  cases hm : E.memDecl? name with
                  | none =>
                      have htarget : E.netArrayElemTarget? env (.arrayElem name [ix]) =
                          .arrayElem name [ix] := by
                        simp only [CoreMemDesign.netArrayElemTarget?]
                        rw [hm, hnorm]
                      simp only [CoreMemDesign.settleAssignAt, htarget]
                      rw [hnorm]
                      simp [CoreMemDesign.settleAssignAtV0, hm, hp' hm, ih]
                  | some md =>
                      have htarget : E.netArrayElemTarget? env (.arrayElem name [ix]) =
                          .arrayElem name [ix] := by
                        simp only [CoreMemDesign.netArrayElemTarget?]
                        rw [hm]
                      simp only [CoreMemDesign.settleAssignAt, htarget]
                      simp [CoreMemDesign.settleAssignAtV0, hm, ih]
              | i :: j :: js, _ =>
                  have htarget : E.netArrayElemTarget? env (.arrayElem name (i :: j :: js)) =
                      .arrayElem name (i :: j :: js) := by
                    cases hm : E.memDecl? name <;>
                      simp [CoreMemDesign.netArrayElemTarget?, CoreMemDesign.netArrayElemIdent?, hm]
                  simp only [CoreMemDesign.settleAssignAt, htarget]
                  simp [CoreMemDesign.settleAssignAtV0]
          | ident name => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
          | partSel name msb lsb =>
              simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
          | concat parts => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
          | arrayBitSel name indices bit =>
              match indices with
              | [] => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0]
              | [_] => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
              | _ :: _ :: _ => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0]
          | arrayPart name indices mode a b =>
              cases indices with
              | nil =>
                  exact hp st view index rest
              | cons first tail =>
                  simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]

          | aggregateMember base path =>
              cases path <;> simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | edge q => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | primitive op target inputs =>
          simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | initial body => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | comb body => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | implicit body => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | event events body =>
          simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | latch body => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
      | unsupported kind text =>
          simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0]

/-- Whether a process is a continuous assignment whose target is a `BitSel` or a one-index
`ArraySel` (the two arms the fix changed). -/
def CoreMemProc.isSelectTarget : CoreMemProc → Bool
  | .assign (.bitSel _ _) _ => true
  | .assign (.arrayElem _ [_]) _ => true
  | .assign (.arrayPart _ [] _ _ _) _ => true
  | _ => false

theorem CoreMemProc.elemWriteAgrees_of_not_select {E : CoreMemDesign} {env : IEnv}
    {elems : List (String × Nat)} (p : CoreMemProc) (h : p.isSelectTarget = false) :
    p.elemWriteAgrees E env elems := by
  cases p with
  | assign target value =>
      cases target with
      | bitSel name select => simp [CoreMemProc.isSelectTarget] at h
      | arrayElem name indices =>
          match indices, h with
          | [], _ => trivial
          | [_], h => simp [CoreMemProc.isSelectTarget] at h
          | _ :: _ :: _, _ => trivial
      | arrayPart name indices mode a b =>
          cases indices with
          | nil => simp [CoreMemProc.isSelectTarget] at h
          | cons first tail => trivial
      | _ => trivial
  | _ => trivial

/-- **Unchanged without element writes**: a process list with no `BitSel` target and no
one-index `ArraySel` target settles exactly as before the fix. -/
theorem CoreMemDesign.settleAssignAt_eq_V0_of_noSelectTarget
    (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) (procs : List CoreMemProc)
    (h : ∀ p ∈ procs, p.isSelectTarget = false) :
    E.settleAssignAt env elems st view index procs =
      E.settleAssignAtV0 env elems st view index procs :=
  E.settleAssignAt_eq_V0 env elems st view index procs
    (fun p hp => CoreMemProc.elemWriteAgrees_of_not_select p (h p hp))

/-- The element-width-1 condition of `execScalarTarget_bitSel_eq_old`, per process: a
`BitSel` target on a one-dimensional vector with a constant in-range index and a right-hand
side that is one bit wide at width 1 in every state; no scalar one-index `ArraySel` target. -/
def CoreMemProc.elemWriteUnit (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) : CoreMemProc → Prop
  | .assign (.bitSel name select) value =>
      elems.lookup name = some 1 ∧
      ∃ (w : Nat) (i : Int) (x : VarId), E.scalarWidth? name = some w ∧
        E.scalar.resolve name = some x ∧ evalInt env select = .ok i ∧ 0 ≤ i ∧
        i < (w : Int) ∧ i < 2 ^ 31 ∧
        ∀ st v, E.evalExpr env elems st (some 1) value = .ok v → v.width = 1
  | .assign (.arrayElem name [ix]) _ =>
      E.memDecl? name ≠ none ∧ E.netArrayElemIdent? env name [ix] = none
  | .assign (.arrayPart name [] mode base widthExpr) value =>
      ∀ st view index rest,
        E.settleAssignAt env elems st view index
            (.assign (.arrayPart name [] mode base widthExpr) value :: rest) =
          E.settleAssignAtV0 env elems st view index
            (.assign (.arrayPart name [] mode base widthExpr) value :: rest)
  | _ => True

theorem CoreMemProc.elemWriteAgrees_of_unit {E : CoreMemDesign} {env : IEnv}
    {elems : List (String × Nat)} (p : CoreMemProc) (h : p.elemWriteUnit E env elems) :
    p.elemWriteAgrees E env elems := by
  cases p with
  | assign target value =>
      cases target with
      | bitSel name select =>
          obtain ⟨hew, w, i, x, hw, hres, hi, hi0, hiw, hi32, hv⟩ := h
          intro st
          exact E.execScalarTarget_bitSel_eq_old env elems st name select value hew hw hres hi hi0
            hiw hi32 (hv st)
      | arrayElem name indices =>
          match indices, h with
          | [], _ => trivial
          | [_], hm => exact ⟨hm.2, fun hn => absurd hn hm.1⟩
          | _ :: _ :: _, _ => trivial
      | arrayPart name indices mode a b =>
          cases indices with
          | nil => exact h
          | cons first tail => trivial
      | _ => trivial
  | _ => trivial

/-- **A settle pass whose every element width is 1 is the old one.** -/
theorem CoreMemDesign.settleAssignAt_eq_V0_of_unit
    (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) (procs : List CoreMemProc)
    (h : ∀ p ∈ procs, p.elemWriteUnit E env elems) :
    E.settleAssignAt env elems st view index procs =
      E.settleAssignAtV0 env elems st view index procs :=
  E.settleAssignAt_eq_V0 env elems st view index procs
    (fun p hp => CoreMemProc.elemWriteAgrees_of_unit p (h p hp))

/-- `settleAssignAt_eq_beforeArrayBitSel`, RESTATED 2026-12-01.  Its previous statement,
`noArrayBitSelTargets procs → settleAssignAt … procs = settleAssignAtBeforeArrayBitSel … procs`,
is FALSE since the element-write fix: the retained `settleAssignAtBeforeArrayBitSel` (verbatim)
writes a `BitSel` or scalar `ArraySel` target with the old `writeScalarBitAssign`, `settleAssignAt`
with `execScalarTarget`.  Counterexample (pinned in
`Examples/system-verilog/sem2/packed_element_assign_e/agree.lean`, `settleThree`): the design
`pea_2d`, `assign o_y[0] = i_a[0]; assign o_y[1] = i_a[1];` on `logic [1:0][2:0]` (two
`.assign (.bitSel ..)` processes, no arrayBitSel target), from the initial state with
`i_a = 101011`: `settleAssignAtBeforeArrayBitSel` gives `o_y = xx1011`, `settleAssignAt` gives
`101011` (every simulator's value).  The true statement adds that every element write agrees
with the old one (`elemWriteAgrees`, e.g. element width 1: `elemWriteAgrees_of_unit`); the
previous statement holds verbatim of the previous definition, `settleAssignAtV0_eq_beforeArrayBitSel`. -/
theorem CoreMemDesign.settleAssignAt_eq_beforeArrayBitSel
    (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) (procs : List CoreMemProc)
    (h : CoreMemProc.noArrayBitSelTargets procs)
    (hw : ∀ p ∈ procs, CoreMemProc.elemWriteAgrees E env elems p) :
    E.settleAssignAt env elems st view index procs =
      E.settleAssignAtBeforeArrayBitSel env elems st view index procs :=
  (E.settleAssignAt_eq_V0 env elems st view index procs hw).trans
    (E.settleAssignAtV0_eq_beforeArrayBitSel env elems st view index procs h)

/-- The restated theorem on a concrete domain: a process list without arrayBitSel targets whose
every `BitSel` target has element width 1, a constant in-range index and a one-bit right-hand side,
and which has no scalar one-index `ArraySel` target, settles as the retained
`settleAssignAtBeforeArrayBitSel`. -/
theorem CoreMemDesign.settleAssignAt_eq_beforeArrayBitSel_of_unit
    (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) (procs : List CoreMemProc)
    (h : CoreMemProc.noArrayBitSelTargets procs)
    (hu : ∀ p ∈ procs, p.elemWriteUnit E env elems) :
    E.settleAssignAt env elems st view index procs =
      E.settleAssignAtBeforeArrayBitSel env elems st view index procs :=
  E.settleAssignAt_eq_beforeArrayBitSel env elems st view index procs h
    (fun p hp => CoreMemProc.elemWriteAgrees_of_unit p (hu p hp))

def CoreMemDesign.settleAssign (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  do
    let _ ← CoreMemPrimitive.checkList procs
    let st0 := E.resetResolvedNets st
    let (st', view') ← E.settleAssignAt env elems st0 (E.scalar.view st0.scalar) 0 procs
    .ok (E.compactScalar st' view')

def CoreMemDesign.settleAssignAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (procs : List CoreMemProc) :
    Res CoreMemState :=
  do
    let _ ← CoreMemPrimitive.checkList procs
    let st0 := E.resetResolvedNets st
    let (st', view') ← E.settleAssignAtAssign env elems st0 (E.scalar.view st0.scalar) 0 procs
    .ok (E.compactScalar st' view')

/-- Re-run the continuous-assignment region until its settled view stops changing.
IEEE 1800-2023 §§4.5 and 10.3 permit source orders that are not topological;
the active region remains live while a driver update causes another driver to
become current.  A bounded run is a loud refusal on a combinational loop, never
a truncated answer. -/
def CoreMemDesign.settleAssignQuiesce (E : CoreMemDesign) (limit : Nat)
    (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: continuous-assignment region did not quiesce within the canonical E bound"
  | n + 1 => do
      let before := E.scalar.view st.scalar
      let next ← E.settleAssign env elems st procs
      let after := E.scalar.view next.scalar
      if before == after then
        .ok next
      else
        E.settleAssignQuiesce n env elems next procs

def CoreMemDesign.settleAssignQuiesceMode (E : CoreMemDesign) (assignmentCtx : Bool)
    (limit : Nat) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: continuous-assignment region did not quiesce within the canonical E bound"
  | n + 1 => do
      let before := E.scalar.view st.scalar
      let next ← if assignmentCtx then E.settleAssignAssign env elems st procs
        else E.settleAssign env elems st procs
      let after := E.scalar.view next.scalar
      if before == after then
        .ok next
      else
        E.settleAssignQuiesceMode assignmentCtx n env elems next procs

def CoreMemDesign.settleCanonical (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  E.settleAssignQuiesce 4096 env elems st procs

def CoreMemDesign.settleCanonicalMode (E : CoreMemDesign) (assignmentCtx : Bool)
    (env : IEnv) (elems : List (String × Nat)) (st : CoreMemState)
    (procs : List CoreMemProc) : Res CoreMemState :=
  E.settleAssignQuiesceMode assignmentCtx 4096 env elems st procs

/-! Continuous assignments and procedural combinational blocks share the
active region.  A combinational block can therefore change a continuous
assignment's source, which in turn must wake a later combinational block in
the same slot.  The ordinary `runComb` fixed point only observes procedural
updates, so this wrapper alternates its retained comb pass with the
source-shaped continuous-assignment settle until both regions are quiet
(IEEE 1800-2023 §4.5). -/
def CoreMemDesign.runCombSettleQuiesceMode (E : CoreMemDesign) (assignmentCtx : Bool)
    (limit : Nat) (before current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: combinational and continuous regions did not quiesce within the canonical E bound"
  | n + 1 => do
      let combed ← if assignmentCtx then E.runCombAssign before current procs
        else E.runComb before current procs
      let settled ← if assignmentCtx then
        E.settleCanonicalMode true E.env E.elems combed procs
      else E.settleCanonical E.env E.elems combed procs
      let beforeView := E.scalar.view current.scalar
      let settledView := E.scalar.view settled.scalar
      if beforeView == settledView then
        .ok settled
      else
        E.runCombSettleQuiesceMode assignmentCtx n combed settled procs

def CoreMemDesign.runCombSettleQuiesce (E : CoreMemDesign) (limit : Nat)
    (before current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: combinational and continuous regions did not quiesce within the canonical E bound"
  | n + 1 => do
      let combed ← E.runComb before current procs
      let settled ← E.settleCanonical E.env E.elems combed procs
      let beforeView := E.scalar.view current.scalar
      let settledView := E.scalar.view settled.scalar
      if beforeView == settledView then
        .ok settled
      else
        E.runCombSettleQuiesce n combed settled procs

def CoreMemDesign.runCombSettleQuiesceAssign (E : CoreMemDesign) (limit : Nat)
    (before current : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  E.runCombSettleQuiesceMode true limit before current procs

def CoreMemDesign.settleAssignWithView (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (procs : List CoreMemProc) :
    Res (CoreMemState × SvState) :=
  do
    let _ ← CoreMemPrimitive.checkList procs
    let st0 := E.resetResolvedNets st
    let view0 := E.scalar.view st0.scalar
    let (st', view') ← E.settleAssignAtAssign env elems st0 view0 0 procs
    .ok (E.compactScalar st' view', view')

def CoreMemDesign.settleAssignWithViewLegacy (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (procs : List CoreMemProc) : Res (CoreMemState × SvState) :=
  do
    let _ ← CoreMemPrimitive.checkList procs
    let st0 := E.resetResolvedNets st
    let view0 := E.scalar.view st0.scalar
    let (st', view') ← E.settleAssignAt env elems st0 view0 0 procs
    .ok (E.compactScalar st' view', view')

def CoreMemDesign.settleAssignWithViewAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (procs : List CoreMemProc) : Res (CoreMemState × SvState) :=
  do
    let _ ← CoreMemPrimitive.checkList procs
    let st0 := E.resetResolvedNets st
    let view0 := E.scalar.view st0.scalar
    let (st', view') ← E.settleAssignAtAssign env elems st0 view0 0 procs
    .ok (E.compactScalar st' view', view')

/-! Structured `$readmemh` initialization (§21.4).  The extractor has already
read and validated the literal words into `PReadmemh`; this route consumes
that typed metadata and never opens a host file. -/
def coreMemHexDigit (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat - '0'.toNat)
  else if c >= 'a' && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
  else if c >= 'A' && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def coreMemHexNat (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (init := 0) fun n c => do
    let digit ← coreMemHexDigit c
    some (n * 16 + digit)

def CoreMemDesign.writeReadmemhMem (E : CoreMemDesign) (st : CoreMemState) (task : PReadmemh)
    (md : CoreMemDecl) (index step : Int) : List String → Res CoreMemState
  | [] => .ok st
  | word :: rest =>
      match coreMemHexNat word with
      | none => .unsupported "SystemTask:readmemh:xz-digit"
      | some n =>
          let target := PLhs.arrayElem md.source.name [.int index]
          match MemState.writeTarget E.env md.source target
              (LVec.ofNat md.shape.elemWidth n) st.memory with
          | .error e => .unsupported e
          | .ok none => .unsupported "SystemTask:readmemh target is outside the memory shape"
          | .ok (some memory) =>
              E.writeReadmemhMem { st with memory } task md (index + step) step rest

def CoreMemDesign.writeReadmemh (E : CoreMemDesign) (st : CoreMemState)
    (task : PReadmemh) : Res CoreMemState :=
  -- IEEE 1800-2023 §21.4 leaves the destination unchanged when the
  -- elaboration-time file name cannot be opened.  The extractor records that
  -- source-shaped case with an empty word list, distinct from a valid file
  -- because valid files are rejected when they contain no words.
  if task.words.isEmpty then .ok st else match E.memDecl? task.target with
  | none => .unsupported s!"SystemTask:readmemh target '{task.target}' is not a declared memory"
  | some md =>
      let shape := md.shape
      let count := (Int.natAbs (shape.msb - shape.lsb)) + 1
      if task.words.length != count then
        .unsupported s!"SystemTask:readmemh:short-file: {task.words.length} words for {count} cells"
      else
        let step : Int := if shape.lsb >= shape.msb then 1 else -1
        E.writeReadmemhMem st task md shape.msb step task.words

def CoreMemDesign.writeReadmemhList (E : CoreMemDesign) (st : CoreMemState) :
    List PReadmemh → Res CoreMemState
  | [] => .ok st
  | task :: rest => do
      let st' ← E.writeReadmemh st task
      E.writeReadmemhList st' rest

/-! A runtime initial task cannot be selected by a two-valued branch test.
Unknown inputs leave the branch outcome open under IEEE 1800-2023 §6.3.1, so
the zero-delay E entry refuses a source-shaped system task before evaluating
the body instead of choosing the simulator's x-optimistic branch. -/
mutual

def initialRuntimeTask : PStmt → Option String
  | .unsupported kind text =>
      match classifySimulationTask kind with
      | .severity => none
      | .terminate => some (simulationTaskTerminationMessage kind text)
      | .other => if kind.startsWith "SysCall:" then some s!"{kind}: {text}" else none
  | .block body => initialRuntimeTaskList body
  | .ifStmt _ yes no =>
      match initialRuntimeTask yes with
      | some msg => some msg
      | none => match no with
          | some branch => initialRuntimeTask branch
          | none => none
  | .caseStmt _ items default? _ _ =>
      match initialRuntimeTaskCases items with
      | some msg => some msg
      | none => match default? with
          | some branch => initialRuntimeTask branch
          | none => none
  | _ => none

def initialRuntimeTaskList : List PStmt → Option String
  | [] => none
  | stmt :: rest =>
      match initialRuntimeTask stmt with
      | some msg => some msg
      | none => initialRuntimeTaskList rest

def initialRuntimeTaskCases : List (List PExpr × PStmt) → Option String
  | [] => none
  | (_, body) :: rest =>
      match initialRuntimeTask body with
      | some msg => some msg
      | none => initialRuntimeTaskCases rest

end

def CoreMemDesign.evalMemoryDeclInitializer (E : CoreMemDesign)
    (shape : MemShape) (expr : PExpr) : Except String LVec :=
  let count := Int.natAbs (shape.msb - shape.lsb) + 1
  let totalWidth := count * shape.elemWidth
  match expr with
  | .repl countExpr arg =>
      -- Assignment-pattern members are context-sized by the unpacked
      -- element type (§10.9.1).  Evaluating the operand self-determined
      -- first would turn 1'b1 into one bit and zero-extend the aggregate.
      -- Check the retained replication count against the instantiated
      -- memory shape, then evaluate one member at its declared width.
      do
        let n ← evalConstInt E.env countExpr
        if n < 0 then
          .error "assignment-pattern replication count is negative"
        else if n.toNat != count then
          .error s!"assignment-pattern replication count {n} does not match memory cell count {count}"
        else do
          let member ← assignVec E.env true shape.elemWidth arg
          .ok (replVec count member)
  | .concat parts =>
      -- Positional assignment-pattern members receive the same element
      -- context individually before their aggregate is concatenated.
      let rec evalParts : List PExpr → Except String (List LVec)
        | [] => .ok []
        | part :: rest => do
            let value ← assignVec E.env true shape.elemWidth part
            let tail ← evalParts rest
            .ok (value :: tail)
      do
        let values ← evalParts parts
        let full := LVec.concatMany values.toArray
        if full.width != totalWidth then
          .error s!"assignment-pattern aggregate has width {full.width}, expected {totalWidth}"
        else
          .ok full
  | _ => assignVec E.env true totalWidth expr

def CoreMemDesign.execMemoryDeclInitializer (E : CoreMemDesign)
    (st : CoreMemState) (md : CoreMemDecl) (expr : PExpr) : Res CoreMemState :=
  let shape := md.shape
  let count := Int.natAbs (shape.msb - shape.lsb) + 1
  let totalWidth := count * shape.elemWidth
  match E.evalMemoryDeclInitializer shape expr with
  | .error msg =>
      .unsupported s!"6.21/10.9.1: initializer for memory '{shape.name}': {msg}"
  | .ok full =>
      if full.width != totalWidth then
        .unsupported s!"6.21/10.9.1: initializer for memory '{shape.name}' has width {full.width}, expected {totalWidth}"
      else
        let step : Int := if shape.lsb >= shape.msb then 1 else -1
        let rec writeCells (k : Nat) (memory : MemState) : Res MemState :=
          if k >= count then
            .ok memory
          else
            let offset := (count - 1 - k) * shape.elemWidth
            let value : LVec := full.extract offset shape.elemWidth
            let index := shape.msb + step * (k : Int)
            let target := PLhs.arrayElem shape.name [.int index]
            match MemState.writeTarget E.env md.source target value memory with
            | .error msg => .unsupported s!"6.21/10.9.1: initializer for memory '{shape.name}' cell {index}: {msg}"
            | .ok none => .unsupported s!"6.21/10.9.1: initializer for memory '{shape.name}' did not write cell {index}"
            | .ok (some memory') => writeCells (k + 1) memory'
        match writeCells 0 st.memory with
        | .ok memory => .ok { st with memory }
        | .timeout => .timeout
        | .unsupported msg => .unsupported msg


def CoreMemDesign.execDeclInitializers (E : CoreMemDesign) (st : CoreMemState) :
    List (String × PExpr × Nat) → Res CoreMemState
  | [] => .ok st
  | (name, expr, width) :: rest =>
      match E.memDecl? name with
      | some md => do
          let st' ← E.execMemoryDeclInitializer st md expr
          E.execDeclInitializers st' rest
      | none => do
          let value ← E.evalExpr E.env E.elems st (some width) expr
          let st' := E.setScalarState st name value
          E.execDeclInitializers st' rest

/-- The time-zero active region run to quiescence (IEEE 1800-2023 §§4.4-4.5,
9.2.2.2, 9.2.2.2.2, 9.4.2.2, 10.3), like any later time slot: every always_comb
and always_latch runs, the continuous assignments settle, every `always @*`
whose reads differ from their values when the processes started (`start`: after
the declaration initializers, §6.8) runs, and this repeats until a pass changes
nothing, so an update re-activates every process that reads it.  An `always @*`
does not run merely because time zero began (§9.2.2.2.2); it was waiting when
the always_comb processes ran ("after all initial and always procedures have
been started", §9.2.2.2), so their updates wake it.  Whether it was already
waiting when an initial procedure or a continuous assignment wrote at time zero
is open (§4.7): canonical E takes "waiting", and `Schedule:implicit-start`
records the race.  Re-running a process whose reads did not change is
idempotent (always_comb self-reads are refused; a latch or an implicit process
with unchanged reads writes what it wrote), so the full-pass fixed point is the
event loop's result.  For a design without `always @*`, a first pass whose
settle changes nothing returns exactly the previous initialState's state. -/
def CoreMemDesign.timeZeroQuiesceMode (E : CoreMemDesign) (assignmentCtx : Bool)
    (start : CoreMemState) (limit : Nat) (st : CoreMemState) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: the time-zero region did not quiesce within the canonical E bound"
  | n + 1 => do
      let combed ← if assignmentCtx then
        E.runCombInitialQuiesceAssign 4096 st E.processes.toList
      else E.runCombInitialQuiesce 4096 st E.processes.toList
      let combedView := E.scalar.view combed.scalar
      let (settled, _) ← if assignmentCtx then
        E.settleAssignWithView E.env E.elems combed combedView E.processes.toList
      else E.settleAssignWithViewLegacy E.env E.elems combed combedView E.processes.toList
      let activated ← if E.hasImplicit then E.runImplicit start settled E.processes.toList
        else .ok settled
      if E.scalar.view activated.scalar == combedView then .ok activated
      else E.timeZeroQuiesceMode assignmentCtx start n activated

def CoreMemDesign.timeZeroQuiesce (E : CoreMemDesign) (start : CoreMemState) (limit : Nat)
    (st : CoreMemState) : Res CoreMemState :=
  E.timeZeroQuiesceMode false start limit st

def CoreMemDesign.timeZeroQuiesceAssign (E : CoreMemDesign) (start : CoreMemState) (limit : Nat)
    (st : CoreMemState) : Res CoreMemState :=
  E.timeZeroQuiesceMode true start limit st

/-- The time-zero computation up to the reactive region: declaration initializers,
the initial process, the continuous-assignment settle; then, when `active`, one
more settle and `tail declared settled`. -/
def CoreMemDesign.initialStateWith (E : CoreMemDesign) (active : Bool)
    (tail : CoreMemState → CoreMemState → Res CoreMemState) : Res CoreMemState := do
  let bodies := E.processes.toList.filterMap fun p =>
    match p with
    | .initial body => some body
    | _ => none
  let declared ← E.execDeclInitializers E.initial E.declInitializers
  let base0 ← if !E.readmemh.isEmpty then
    match bodies with
    | [_] => E.writeReadmemhList declared E.readmemh
    | [] => .unsupported "SystemTask:readmemh metadata has no initial process"
    | _ => .unsupported "SystemTask:readmemh: multiple initial processes are outside this cycle entry"
  else match bodies with
    | [] => .ok declared
    | [body] =>
        match initialRuntimeTask body with
        | some msg => .unsupported s!"Initial:runtime: {msg}"
        | none => E.execInitialStmt E.env E.elems E.initial 4096 body
    | _ => .unsupported "T2:Initial: multiple initial processes are outside this cycle entry"
  let base := base0
  -- The time-zero active region is the same continuous-assignment region as a
  -- slot.  It must quiesce rather than take one source-order pass: IEEE
  -- 1800-2023 §§4.5 and 10.3 permit a driver to update a later assignment,
  -- which can then update an earlier one in the same time slot.
  let settled ← E.settleCanonical E.env E.elems base E.processes.toList
  if !active then
    .ok settled
  else
    let (settled, _) ←
      E.settleAssignWithView E.env E.elems settled (E.scalar.view settled.scalar) E.processes.toList
    tail declared settled

def CoreMemDesign.runEdges (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (before after : SvState) : List CoreMemProc → CoreMemExec
  | [] => .ok { state := st, scalarQ := [], memoryQ := [] }
  | .edge p :: rest =>
      if p.fires before after then do
        let a ← E.execStmt env elems st p.body
        let b ← E.runEdges env elems a.state before after rest
        .ok (CoreMemExec.append a b)
      else E.runEdges env elems st before after rest
  | .event events body :: rest =>
      if coreMemEventsFire before after events then do
        let a ← E.execStmt env elems st body
        let b ← E.runEdges env elems a.state before after rest
        .ok (CoreMemExec.append a b)
      else E.runEdges env elems st before after rest
  | .initial _ :: rest => E.runEdges env elems st before after rest
  | .implicit _ :: rest => E.runEdges env elems st before after rest
  | _ :: rest => E.runEdges env elems st before after rest

/-! Normative region relation for the retained edge executor.  A process
activated by a blocking write is an Active-region activation and therefore
precedes every NBA commit from that slot.  The executor below realizes this
relation by rescanning unhandled edge processes against the state after each
blocking activation. -/
inductive CoreMemRegion where
  | active (process : Nat)
  | nba
deriving Repr, BEq

/-! The normative scheduling relation has one deliberate source of
    nondeterminism: any still-runnable Active process may be selected next.
    The NBA region is a phase boundary, so no Active selection is legal after
    it.  The relation is over traces rather than over the implementation's
    source-order scan. -/
inductive CoreMemRegionOrder : List CoreMemRegion → Prop where
  | nba : CoreMemRegionOrder [.nba]
  | active (process : Nat) {tail : List CoreMemRegion} :
      CoreMemRegionOrder tail → CoreMemRegionOrder (.active process :: tail)

def coreMemActiveBeforeNba : List CoreMemRegion → Prop
  | [] => True
  | .nba :: rest => rest.all (fun r => match r with | .active _ => False | .nba => True)
  | .active _ :: rest => coreMemActiveBeforeNba rest

theorem CoreMemRegionOrder.activeBeforeNba {trace : List CoreMemRegion}
    (h : CoreMemRegionOrder trace) : coreMemActiveBeforeNba trace := by
  induction h with
  | nba => simp [coreMemActiveBeforeNba]
  | @active process tail htail ih =>
      simpa [coreMemActiveBeforeNba] using ih

theorem coreMemRegionOrder_active (indices : List Nat) :
    CoreMemRegionOrder (indices.reverse.map CoreMemRegion.active ++ [.nba]) := by
  have h : ∀ xs : List Nat,
      CoreMemRegionOrder (xs.map CoreMemRegion.active ++ [.nba]) := by
    intro xs
    induction xs with
    | nil => exact .nba
    | cons i rest ih =>
        simpa [List.map_cons, List.append_assoc] using
          (CoreMemRegionOrder.active i ih)
  exact h indices.reverse

def CoreMemDesign.runEdgesActivePending (E : CoreMemDesign) (after current : SvState)
    (ran : List Nat) (index : Nat) : List CoreMemProc → Bool
  | [] => false
  | p :: rest =>
      (!ran.contains index && CoreMemProc.firesIn after current p) ||
        E.runEdgesActivePending after current ran (index + 1) rest

def CoreMemDesign.runEdgesActiveScan (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (before after : SvState) (index : Nat) (ran : List Nat) :
    CoreMemExecResult → List CoreMemProc → Res (CoreMemExecResult × List Nat)
  | acc, [] => .ok (acc, ran)
  | acc, p :: rest =>
      let current := E.scalar.view acc.state.scalar
      let fires := CoreMemProc.firesIn before after p ||
        CoreMemProc.firesIn after current p
      if ran.contains index || !fires then
        E.runEdgesActiveScan env elems before after (index + 1) ran acc rest
      else
        match p with
        | .edge q => do
            let a ← E.execStmtFuelAssign env elems acc.state [] 4096 q.body
            let next := CoreMemExec.append acc a
            E.runEdgesActiveScan env elems before after (index + 1)
              (index :: ran) next rest
        | .event events body => do
            let a ← E.execStmtFuelAssign env elems acc.state [] 4096 body
            let next := CoreMemExec.append acc a
            E.runEdgesActiveScan env elems before after (index + 1)
              (index :: ran) next rest
        | _ => E.runEdgesActiveScan env elems before after (index + 1) ran acc rest

def CoreMemDesign.runEdgesActiveFuelWithRan (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (before after : SvState) (fuel : Nat) (ran : List Nat)
    (acc : CoreMemExecResult) (procs : List CoreMemProc) :
    Res (CoreMemExecResult × List Nat) :=
  match fuel with
  | 0 => .unsupported "4.5: Active region did not quiesce before NBA commit"
  | fuel + 1 => do
      let (next0, ran') ← E.runEdgesActiveScan env elems before after 0 ran acc procs
      /- A blocking activation updates the active-region source graph before
         NBA delivery.  Re-settle continuous and primitive drivers here so
         an edge through `assign` or a gate is visible to the same Active
         region, as required by §§4.4 and 4.5. -/
      let settled ← E.settleCanonical env elems next0.state procs
      let next := { next0 with state := settled }
      let current := E.scalar.view next.state.scalar
      if E.runEdgesActivePending after current ran' 0 procs then
        E.runEdgesActiveFuelWithRan env elems before after fuel ran' next procs
      else .ok (next, ran')

def CoreMemDesign.runEdgesActiveFuel (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (before after : SvState) (fuel : Nat) (ran : List Nat)
    (acc : CoreMemExecResult) (procs : List CoreMemProc) : CoreMemExec :=
  do
    let (result, _) ← E.runEdgesActiveFuelWithRan env elems before after fuel ran acc procs
    .ok result

def CoreMemDesign.runEdgesActiveWithOrder (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState)
    (before after : SvState) (procs : List CoreMemProc) :
    Res (CoreMemExecResult × List CoreMemRegion) := do
  let (result, ran) ← E.runEdgesActiveFuelWithRan env elems before after 4096 []
    { state := st, scalarQ := [], memoryQ := [] } procs
  .ok (result, ran.reverse.map CoreMemRegion.active ++ [.nba])

theorem CoreMemDesign.runEdgesActiveWithOrder_link
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {before after : SvState} {procs : List CoreMemProc}
    {result : CoreMemExecResult} {trace : List CoreMemRegion}
    (h : E.runEdgesActiveWithOrder env elems st before after procs = .ok (result, trace)) :
    CoreMemRegionOrder trace := by
  unfold CoreMemDesign.runEdgesActiveWithOrder at h
  cases hf : E.runEdgesActiveFuelWithRan env elems before after 4096 []
      { state := st, scalarQ := [], memoryQ := [] } procs with
  | timeout => simp [hf] at h
  | unsupported msg => simp [hf] at h
  | ok pair =>
      obtain ⟨result', ran⟩ := pair
      simp [hf] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [List.map] using coreMemRegionOrder_active ran

def CoreMemDesign.runEdgesActive (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState)
    (before after : SvState) (procs : List CoreMemProc) : CoreMemExec :=
  E.runEdgesActiveFuel env elems before after 4096 []
    { state := st, scalarQ := [], memoryQ := [] } procs

def CoreMemDesign.runEdgesRoute (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (before after : SvState) : List CoreMemProc → CoreMemExec
  | [] => .ok { state := st, scalarQ := [], memoryQ := [] }
  | .edge p :: rest =>
      if p.fires before after then do
        let a ← E.execStmtRoute env elems st p.body
        let b ← E.runEdgesRoute env elems a.state before after rest
        .ok (CoreMemExec.append a b)
      else E.runEdgesRoute env elems st before after rest
  | .event events body :: rest =>
      if coreMemEventsFire before after events then do
        let a ← E.execStmtRoute env elems st body
        let b ← E.runEdgesRoute env elems a.state before after rest
        .ok (CoreMemExec.append a b)
      else E.runEdgesRoute env elems st before after rest
  | .initial _ :: rest => E.runEdgesRoute env elems st before after rest
  | .implicit _ :: rest => E.runEdgesRoute env elems st before after rest
  | _ :: rest => E.runEdgesRoute env elems st before after rest

def CoreMemDesign.applyMemoryInputs (E : CoreMemDesign) (entry : SvState)
    (memory : MemState) : MemState :=
  E.memories.toList.foldl (fun mem md =>
    if !md.source.isInput then mem else
      let count := (Int.natAbs (md.shape.msb - md.shape.lsb)) + 1
      (List.range count).foldl (fun m k =>
        let ki : Int := Int.ofNat k
        let i := if md.shape.lsb >= md.shape.msb then md.shape.msb + ki else md.shape.msb - ki
        match SvState.lookup entry (md.source.name ++ "[" ++ toString i ++ "]") with
        | none => m
        | some v => (m.writeId md.shape.id i (md.shape.convert v)).getD m) mem) memory

/-- The data step's `always @*` activation, iterated with the always_comb
processes until the comb pass changes nothing (IEEE 1800-2023 §§4.4-4.5): an
`always @*` update re-activates an always_comb that reads it, exactly as the
time-zero loop does (issue 13, audit finding 4: with `always @*` kept as its own
process, `always @* t = a | 1'b1; always_comb y = t;` left y = x after `a`
changed), and an always_comb update re-activates an `always @*` that reads it.
The implicit processes are re-armed against `implBefore` and the comb processes
against `combBefore`, as in the single passes this replaces; re-running a
process whose reads did not change is idempotent.  When the comb pass changes
nothing the implicit pass's own state is returned, which is the previous single
implicit pass. -/
def CoreMemDesign.implicitCombQuiesce (E : CoreMemDesign) (implBefore combBefore : CoreMemState)
    (limit : Nat) (cur : CoreMemState) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: implicit and always_comb region did not quiesce within the canonical E bound"
  | n + 1 => do
      let activated ← E.runImplicit implBefore cur E.processes.toList
      if !E.hasComb then .ok activated else
      let combed ← E.runCombSettleQuiesceAssign 4096 combBefore activated E.processes.toList
      if E.scalar.view combed.scalar == E.scalar.view activated.scalar then .ok activated
      else E.implicitCombQuiesce implBefore combBefore n combed

/-- One edge/NBA/settle pass.  `edgeQuiesce` iterates this source-shaped pass
when its committed view causes another event in the same slot. -/
def CoreMemDesign.edgePassLegacy (E : CoreMemDesign)
    (st : CoreMemState) (before after : SvState) (combBefore : CoreMemState) : Res CoreMemState := do
  let edge ← E.runEdges E.env E.elems st before after E.processes.toList
  let committedStore := E.scalarEdge.commit edge.state.scalar edge.scalarQ
  let memory ← match edge.state.memory.commitNba edge.memoryQ with
    | some m => .ok m
    | none => .unsupported "10.4.2: memory NBA commit lost its declaration identity"
  let committed := E.normalizeScalar edge.state committedStore
  let settled ← E.settleCanonical E.env E.elems { committed with memory } E.processes.toList
  let activated ← if E.hasImplicit then
      E.implicitCombQuiesce st combBefore 4096 settled
    else .ok settled
  let combed ← if E.hasComb then
      E.runCombSettleQuiesce 4096 combBefore activated E.processes.toList
    else E.settleCanonical E.env E.elems activated E.processes.toList
  .ok combed

def CoreMemDesign.edgePass (E : CoreMemDesign)
    (st : CoreMemState) (before after : SvState) (combBefore : CoreMemState) : Res CoreMemState := do
  let edge ← E.runEdges E.env E.elems st before after E.processes.toList
  let committedStore := E.scalarEdge.commit edge.state.scalar edge.scalarQ
  let memory ← match edge.state.memory.commitNba edge.memoryQ with
    | some m => .ok m
    | none => .unsupported "10.4.2: memory NBA commit lost its declaration identity"
  let committed := E.normalizeScalar edge.state committedStore
  let settled ← E.settleCanonical E.env E.elems { committed with memory } E.processes.toList
  let activated ← if E.hasImplicit then
      E.implicitCombQuiesce st combBefore 4096 settled
    else .ok settled
  let combed ← if E.hasComb then
      E.runCombSettleQuiesce 4096 combBefore activated E.processes.toList
    else E.settleCanonical E.env E.elems activated E.processes.toList
  .ok combed

def CoreMemDesign.edgePassRegionWithOrder
    (E : CoreMemDesign) (st : CoreMemState) (before after : SvState)
    (combBefore : CoreMemState) : Res (CoreMemState × SvState × List CoreMemRegion) := do
  let (edge, trace) ← E.runEdgesActiveWithOrder E.env E.elems st before after E.processes.toList
  let activeView := E.scalar.view edge.state.scalar
  let committedStore := E.scalarEdge.commit edge.state.scalar edge.scalarQ
  let memory ← match edge.state.memory.commitNba edge.memoryQ with
    | some m => .ok m
    | none => .unsupported "10.4.2: memory NBA commit lost its declaration identity"
  let committed := E.normalizeScalar edge.state committedStore
  let settled ← E.settleCanonical E.env E.elems { committed with memory } E.processes.toList
  let activated ← if E.hasImplicit then
      E.implicitCombQuiesce st combBefore 4096 settled
    else .ok settled
  let combed ← if E.hasComb then
      E.runCombSettleQuiesce 4096 combBefore activated E.processes.toList
    else E.settleCanonical E.env E.elems activated E.processes.toList
  .ok (combed, activeView, trace)

def CoreMemDesign.edgePassRegion
    (E : CoreMemDesign) (st : CoreMemState) (before after : SvState)
    (combBefore : CoreMemState) : Res (CoreMemState × SvState) := do
  let (next, active, _) ← E.edgePassRegionWithOrder st before after combBefore
  .ok (next, active)

theorem CoreMemDesign.edgePassRegionWithOrder_link
    {E : CoreMemDesign} {st : CoreMemState} {before after : SvState}
    {trace : List CoreMemRegion} {edge : CoreMemExecResult}
    (h : E.runEdgesActiveWithOrder E.env E.elems st before after E.processes.toList =
      .ok (edge, trace)) :
    CoreMemRegionOrder trace :=
  E.runEdgesActiveWithOrder_link h

def CoreMemDesign.edgeQuiesceRegion (E : CoreMemDesign) (limit : Nat)
    (st : CoreMemState) (before after : SvState) (combBefore : CoreMemState) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: event slot did not quiesce within the canonical E bound"
  | n + 1 => do
      let (next, activeView) ← E.edgePassRegion st before after combBefore
      let nextView := E.scalar.view next.scalar
      let caused := E.processes.toList.any (CoreMemProc.firesIn activeView nextView)
      if caused then E.edgeQuiesceRegion n next activeView nextView next
      else .ok next

theorem CoreMemDesign.edgeQuiesceRegion_succ_of_no_followup
    {E : CoreMemDesign} {n : Nat} {st next combBefore : CoreMemState}
    {before after active : SvState}
    (hp : E.edgePassRegion st before after combBefore = .ok (next, active))
    (hc : E.processes.toList.any (CoreMemProc.firesIn active
      (E.scalar.view next.scalar)) = false) :
    E.edgeQuiesceRegion (n + 1) st before after combBefore = .ok next := by
  rw [CoreMemDesign.edgeQuiesceRegion]
  simp only [hp, Res.ok_bind, Prod.mk.injEq]
  rw [hc]
  rfl

theorem CoreMemDesign.edgePass_eq_legacy_of_no_region_guard
    {E : CoreMemDesign} (h : E.regionOrderGuard = false)
    (st : CoreMemState) (before after : SvState) (combBefore : CoreMemState) :
    E.edgePass st before after combBefore =
      E.edgePassLegacy st before after combBefore := by
  simp [CoreMemDesign.edgePass, CoreMemDesign.edgePassLegacy, h]

/-- Run edge/NBA/settle passes until the commit causes no further edge event.
IEEE 1800-2023 §§4.4 and 4.5 schedule NBA-caused events in the same time slot.
The bound is an executor guard: exhaustion is a loud refusal, never a truncated
trace. -/
def CoreMemDesign.edgeQuiesce (E : CoreMemDesign) (limit : Nat)
    (st : CoreMemState) (before after : SvState) (combBefore : CoreMemState) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: event slot did not quiesce within the canonical E bound"
  | n + 1 => do
      let next ← E.edgePass st before after combBefore
      let nextView := E.scalar.view next.scalar
      let caused := E.processes.toList.any (CoreMemProc.firesIn after nextView)
      if caused then E.edgeQuiesce n next after nextView next
      else .ok next

/-- Time zero's event phase (issue 13 round 3; IEEE 1800-2023 §§9.2.2.2, 9.2.2.3,
9.4.2).  always_comb and always_latch run once at time zero "after all initial and
always procedures have been started", so their updates -- and the continuous
assignment and `always @*` updates those cause -- are events that wake every edge
and event control already waiting, exactly as in a later slot: the edge/NBA slot
machinery (`edgeQuiesce`) runs on them, to quiescence.  `pre` is the state before
the always_comb pass (after the initial procedure and the continuous settle),
`post` the reactive region's fixed point.  Updates made before `pre` by an initial
procedure or a continuous assignment are not seen: whether the waiting process had
reached its event control then is open (§4.7), recorded as `Event:time-zero`. -/
def CoreMemDesign.timeZeroEvents (E : CoreMemDesign) (pre post : CoreMemState) :
    Res CoreMemState :=
  let before := E.scalar.view pre.scalar
  let after := E.scalar.view post.scalar
  if E.processes.toList.any (CoreMemProc.firesIn before after) then
    E.edgeQuiesce 4096 post before after post
  else .ok post

/-- Whether the design has an edge or event-list process (one that can be woken by
an update at time zero). -/
def CoreMemDesign.hasEventProc (E : CoreMemDesign) : Bool :=
  E.processes.toList.any fun p =>
    match p with
    | .edge _ | .event _ _ => true
    | _ => false

theorem coreMemResBindOk {α : Type} (m : Res α) : (m >>= fun a => Res.ok a) = m := by
  cases m <;> rfl

theorem CoreMemDesign.timeZeroEvents_of_noEvent {E : CoreMemDesign}
    (hev : E.hasEventProc = false) (pre post : CoreMemState) :
    E.timeZeroEvents pre post = .ok post := by
  have hno : E.processes.toList.any (CoreMemProc.firesIn (E.scalar.view pre.scalar)
      (E.scalar.view post.scalar)) = false := by
    simp only [CoreMemDesign.hasEventProc, List.any_eq_false] at hev
    simp only [List.any_eq_false]
    intro p hp
    have := hev p hp
    cases p <;> simp_all [CoreMemProc.firesIn]
  simp [CoreMemDesign.timeZeroEvents, hno]

/-- Time zero: the reactive region run to quiescence (`timeZeroQuiesce`), then its
updates delivered to the waiting edge and event controls (`timeZeroEvents`).  A run
starts at `CoreMemDesign.startState` (this state, then the edge-input preamble). -/
def CoreMemDesign.initialState (E : CoreMemDesign) : Res CoreMemState :=
  E.initialStateWith (E.hasComb || E.hasImplicit) fun declared settled => do
    let quiet ← E.timeZeroQuiesceAssign declared 4096 settled
    E.timeZeroEvents settled quiet

/-- The previous time zero, retained (issue 13, audit finding 1): one always_comb
quiesce and ONE final continuous settle, with no `always @*` activation.  It is
not the standard's time zero when that final settle changes a value an
always_comb reads (t27: `always_comb v = 1; assign w = v; always_comb y = w;`
leaves y = x here; Icarus and Xcelium give y = 1).  `initialState_eq_onePass`
states where the two agree. -/
def CoreMemDesign.initialStateOnePass (E : CoreMemDesign) : Res CoreMemState :=
  E.initialStateWith E.hasComb fun _ settled => do
    let combed ← E.runCombInitialQuiesceAssign 4096 settled E.processes.toList
    let combedView := E.scalar.view combed.scalar
    let (final, _) ← E.settleAssignWithView E.env E.elems combed combedView E.processes.toList
    .ok final

/-- One pass of the time-zero loop is the previous one-pass time zero when the
design has no `always @*` and the settle after the always_comb pass changes no
value. -/
theorem CoreMemDesign.timeZeroQuiesce_succ_of_quiet {E : CoreMemDesign} {start st : CoreMemState}
    {n : Nat} (himp : E.hasImplicit = false)
    (hq : ∀ combed settled v, E.runCombInitialQuiesceAssign 4096 st E.processes.toList = .ok combed →
      E.settleAssignWithView E.env E.elems combed (E.scalar.view combed.scalar)
          E.processes.toList = .ok (settled, v) →
        (E.scalar.view settled.scalar == E.scalar.view combed.scalar) = true) :
    E.timeZeroQuiesceAssign start (n + 1) st = (do
      let combed ← E.runCombInitialQuiesceAssign 4096 st E.processes.toList
      let combedView := E.scalar.view combed.scalar
      let (final, _) ← E.settleAssignWithView E.env E.elems combed combedView E.processes.toList
      .ok final) := by
  simp only [CoreMemDesign.timeZeroQuiesceAssign, CoreMemDesign.timeZeroQuiesceMode]
  cases hc : E.runCombInitialQuiesceAssign 4096 st E.processes.toList with
  | ok combed =>
      cases hs : E.settleAssignWithView E.env E.elems combed (E.scalar.view combed.scalar)
          E.processes.toList with
      | ok p =>
          obtain ⟨settled, v⟩ := p
          have h : E.scalar.view settled.scalar = E.scalar.view combed.scalar := by
            simpa using hq combed settled v hc hs
          simp [himp, hs, h]
      | timeout => simp [hs]
      | unsupported m => simp [hs]
  | timeout => first | rfl | simp
  | unsupported m => first | rfl | simp

/-- **New time zero = previous time zero outside a stated set** (issue 13): the
two agree on every design without `always @*`, without an edge or event-list
process, and on which the continuous settle after an always_comb quiesce never
changes a value.  Outside that set the previous one is not the standard's time
zero: t27 (`always_comb v = 1; assign w = v; always_comb y = w;`, one pass y = x,
standard y = 1) and n01 (`always_comb v = 1; always @(v) y = v;`, one pass y = x,
standard y = 1, §9.2.2.2). -/
theorem CoreMemDesign.initialState_eq_onePass {E : CoreMemDesign} (himp : E.hasImplicit = false)
    (hev : E.hasEventProc = false)
    (hq : ∀ st combed settled v, E.runCombInitialQuiesceAssign 4096 st E.processes.toList = .ok combed →
      E.settleAssignWithView E.env E.elems combed (E.scalar.view combed.scalar)
          E.processes.toList = .ok (settled, v) →
        (E.scalar.view settled.scalar == E.scalar.view combed.scalar) = true) :
    E.initialState = E.initialStateOnePass := by
  unfold CoreMemDesign.initialState CoreMemDesign.initialStateOnePass
  rw [himp, Bool.or_false]
  congr 1
  funext declared settled
  rw [← CoreMemDesign.timeZeroQuiesce_succ_of_quiet (start := declared) (n := 4095) himp
    (hq settled)]
  simp only [CoreMemDesign.timeZeroEvents_of_noEvent hev]
  rw [coreMemResBindOk]

#print axioms CoreMemDesign.initialState_eq_onePass


theorem CoreMemDesign.edgeQuiesce_succ_of_no_followup
    {E : CoreMemDesign} {n : Nat} {st next combBefore : CoreMemState} {before after : SvState}
    (hp : E.edgePass st before after combBefore = .ok next)
    (hc : E.processes.toList.any
      (CoreMemProc.firesIn after (E.scalar.view next.scalar)) = false) :
    E.edgeQuiesce (n + 1) st before after combBefore = .ok next := by
  rw [CoreMemDesign.edgeQuiesce]
  simp only [hp, Res.ok_bind, hc, Bool.false_eq_true, ↓reduceIte]


/-- **B3 conservativity**: on a slot whose first edge/NBA/settle pass causes
no further retained edge event, the in-slot iterator is the identity.  This is
the exact pre-B3 admitted fragment; designs with a follow-up event take the
new §4.4/§4.5 iteration path instead. -/
theorem CoreMemDesign.edgeQuiesce_eq_edgePass_of_no_followup
    {E : CoreMemDesign} {st combBefore next : CoreMemState} {before after : SvState}
    (hp : E.edgePass st before after combBefore = .ok next)
    (hc : E.processes.toList.any
      (CoreMemProc.firesIn after (E.scalar.view next.scalar)) = false) :
    E.edgeQuiesce 4096 st before after combBefore = .ok next := by
  apply CoreMemDesign.edgeQuiesce_succ_of_no_followup (n := 4095) hp hc

#print axioms CoreMemDesign.edgeQuiesce_eq_edgePass_of_no_followup

def CoreMemDesign.prepareStep (E : CoreMemDesign) (st : CoreMemState) (entry : SvState) :
    Res (CoreMemState × SvState × SvState) := do
  let inputStore := E.scalar.applyInputs st.scalar entry
  let memoryInput := E.applyMemoryInputs entry st.memory
  let inputState := E.normalizeScalar { st with memory := memoryInput } inputStore
  let pre0 ← E.settleCanonical E.env E.elems inputState E.processes.toList
  let pre ← if E.hasComb then
      E.runCombSettleQuiesce 4096 st pre0 E.processes.toList
    else .ok pre0
  let pre ← if E.hasImplicit then
      E.implicitCombQuiesce st st 4096 pre
    else .ok pre
  let pre ← E.settleCanonical E.env E.elems pre E.processes.toList
  .ok (pre, E.scalar.view st.scalar, E.scalar.view pre.scalar)

def CoreMemDesign.stepOnePassTrace (E : CoreMemDesign) (st : CoreMemState) (entry : SvState) :
    Res (CoreMemState × Bool) := do
  let (pre, before, after) ← E.prepareStep st entry
  if E.regionOrderGuard then
    let (next, activeView) ← E.edgePassRegion pre before after pre
    let nextView := E.scalar.view next.scalar
    let caused := E.processes.toList.any (CoreMemProc.firesIn activeView nextView)
    .ok (next, caused)
  else
    let next ← E.edgePass pre before after pre
    let nextView := E.scalar.view next.scalar
    let caused := E.processes.toList.any (CoreMemProc.firesIn after nextView)
    .ok (next, caused)

def CoreMemDesign.step (E : CoreMemDesign) (st : CoreMemState) (entry : SvState) : Res CoreMemState := do
  let (pre, before, after) ← E.prepareStep st entry
  if E.regionOrderGuard then
    E.edgeQuiesceRegion 4096 pre before after pre
  else E.edgeQuiesce 4096 pre before after pre

/-! Conservativity is stated at the public slot boundary.  A design whose
    parser-tree driver closure has no blocking-derived clock follows exactly
    the retained executor, including its existing quiescence iteration. -/
theorem CoreMemDesign.step_eq_legacy_of_no_region_guard
    {E : CoreMemDesign} (h : E.regionOrderGuard = false)
    (st : CoreMemState) (entry : SvState) :
    E.step st entry = (do
      let (pre, before, after) ← E.prepareStep st entry
      E.edgeQuiesce 4096 pre before after pre) := by
  simp [CoreMemDesign.step, h]

theorem CoreMemDesign.step_eq_stepOnePass_of_no_followup
    {E : CoreMemDesign} {st : CoreMemState} {entry : SvState} {next : CoreMemState}
    (h : E.stepOnePassTrace st entry = .ok (next, false)) :
    E.step st entry = .ok next := by
  unfold CoreMemDesign.stepOnePassTrace at h
  cases hp : E.prepareStep st entry with
  | timeout => simp [hp] at h
  | unsupported msg => simp [hp] at h
  | ok triple =>
      obtain ⟨pre, before, after⟩ := triple
      simp only [hp, Res.ok_bind] at h
      by_cases hg : E.regionOrderGuard = true
      · rw [hg] at h
        cases he : E.edgePassRegion pre before after pre with
        | timeout => simp [he] at h
        | unsupported msg => simp [he] at h
        | ok pair =>
            obtain ⟨next', active⟩ := pair
            simp only [he, Res.ok_bind, if_true] at h
            injection h with hpair
            injection hpair with hnext hcause
            simp only [CoreMemDesign.step, hp, Res.ok_bind, hg]
            simpa [hnext] using
              (CoreMemDesign.edgeQuiesceRegion_succ_of_no_followup he hcause)
      · have hfalse : E.regionOrderGuard = false := by
          apply Bool.eq_false_iff.mpr
          exact hg
        rw [hfalse] at h
        cases he : E.edgePass pre before after pre with
        | timeout => simp [he] at h
        | unsupported msg => simp [he] at h
        | ok pair =>
            obtain ⟨next', caused⟩ := pair
            simp only [he, Res.ok_bind, Bool.false_eq_true, ↓reduceIte] at h
            injection h with hpair
            injection hpair with hnext hcause
            simpa [CoreMemDesign.step, hp, hfalse, hnext] using
              (CoreMemDesign.edgeQuiesce_eq_edgePass_of_no_followup he hcause)

#print axioms CoreMemDesign.step_eq_stepOnePass_of_no_followup


def CoreMemDesign.edgePassRoute (E : CoreMemDesign)
    (st : CoreMemState) (before after : SvState) (combBefore : CoreMemState) : Res CoreMemState := do
  let edge ← E.runEdgesRoute E.env E.elems st before after E.processes.toList
  let committedStore := E.scalarEdge.commit edge.state.scalar edge.scalarQ
  let memory ← match edge.state.memory.commitNba edge.memoryQ with
    | some m => .ok m
    | none => .unsupported "10.4.2: memory NBA commit lost its declaration identity"
  let committed := E.normalizeScalar edge.state committedStore
  let settled ← E.settleCanonicalMode true E.env E.elems { committed with memory } E.processes.toList
  let activated ← if E.hasImplicit then E.implicitCombQuiesce st combBefore 4096 settled
    else .ok settled
  let combed ← if E.hasComb then E.runCombSettleQuiesceAssign 4096 combBefore activated E.processes.toList
    else E.settleCanonicalMode true E.env E.elems activated E.processes.toList
  .ok combed

def CoreMemDesign.prepareStepRoute (E : CoreMemDesign) (st : CoreMemState) (entry : SvState) :
    Res (CoreMemState × SvState × SvState) := do
  let inputStore := E.scalar.applyInputs st.scalar entry
  let memoryInput := E.applyMemoryInputs entry st.memory
  let inputState := E.normalizeScalar { st with memory := memoryInput } inputStore
  let pre0 ← E.settleCanonicalMode true E.env E.elems inputState E.processes.toList
  let pre ← if E.hasComb then
      E.runCombSettleQuiesceAssign 4096 st pre0 E.processes.toList
    else .ok pre0
  let pre ← if E.hasImplicit then
      E.implicitCombQuiesce st st 4096 pre
    else .ok pre
  let pre ← E.settleCanonicalMode true E.env E.elems pre E.processes.toList
  .ok (pre, E.scalar.view st.scalar, E.scalar.view pre.scalar)

def CoreMemDesign.edgeQuiesceRoute (E : CoreMemDesign) (limit : Nat)
    (st : CoreMemState) (before after : SvState) (combBefore : CoreMemState) : Res CoreMemState :=
  match limit with
  | 0 => .unsupported "4.5: event slot did not quiesce within the canonical E bound"
  | n + 1 => do
      let next ← E.edgePassRoute st before after combBefore
      let nextView := E.scalar.view next.scalar
      let caused := E.processes.toList.any (CoreMemProc.firesIn after nextView)
      if caused then E.edgeQuiesceRoute n next after nextView next
      else .ok next

def CoreMemDesign.stepRoute (E : CoreMemDesign) (st : CoreMemState) (entry : SvState) : Res CoreMemState := do
  let (pre, before, after) ← E.prepareStepRoute st entry
  if E.regionOrderGuard then
    E.edgeQuiesceRegion 4096 pre before after pre
  else
    E.edgeQuiesceRoute 4096 pre before after pre

def runCoreMemRepeat (st : CoreMemState) : List SvState → Res (List CoreMemState)
  | [] => .ok []
  | _ :: rest => do
      let tail ← runCoreMemRepeat st rest
      .ok (st :: tail)

def runCoreMemRows (E : CoreMemDesign) (st : CoreMemState) : List SvState → Res (List CoreMemState)
  | [] => .ok []
  | row :: rest => do
      let st' ← E.step st row
      let tail ← if row.isEmpty && E.scalarAssignInputsOnly then
          runCoreMemRepeat st' rest
        else runCoreMemRows E st' rest
      .ok (st' :: tail)

def CoreMemState.view (E : CoreMemDesign) (st : CoreMemState) : SvState := E.scalar.view st.scalar

/-! ## Kernel smoke checks -/

private def smokeShape : MemShape :=
  { name := "s", elemWidth := 4, msb := 0, lsb := 2, id := { decl := 0 } }

private def smokeDecl : PDecl :=
  { name := "s", type := .packed [⟨.binary (.m0 .sub) (.paramRef "W" none) (.int 1), .int 0⟩] none,
    unpackedDims := [⟨.int 0, .binary (.m0 .sub) (.paramRef "P" none) (.int 1)⟩] }

#guard (smokeDecl.memShapeWithId? { vals := [("W", 4), ("P", 3)] } { decl := 0 }).toOption ==
  some smokeShape

/-! The audit's W1 refusal fixture (mclock-audit/audit_tb/t01_nba_glitch):
`p <= 1; if (c) p <= 0;` is followed by an edge process clocked by `p`.
The helper must identify `p` before elaboration can retain a canonical E
design. -/
private def auditW1Processes : List PProcess :=
  [.alwaysFF "clk"
      (.block [
        .nbaAssign "p" (.lit (.ofNat 1 1)),
        .ifStmt (.ident "c") (.nbaAssign "p" (.lit (.ofNat 1 0))) none]),
   .alwaysFF "p" (.nbaAssign "seen" (.lit (.ofNat 1 1)))]

#guard coreMemFirstRepeatedEventSource
    (coreMemEventSources auditW1Processes) auditW1Processes == some "p"

private def auditW2Processes : List PProcess :=
  [.alwaysPlain "clk"
      (.block [
        .blockingAssign "g" (.lit (.ofNat 1 1)),
        .blockingAssign "g" (.lit (.ofNat 1 0))]),
   .alwaysPlain "g" (.nbaAssign "seen" (.lit (.ofNat 1 1)))]

#guard coreMemFirstRepeatedEventSource
    (coreMemEventSources auditW2Processes) auditW2Processes == some "g"
#guard coreMemSourceHasBlockingWrite "g" auditW2Processes

private def auditW3Processes : List PProcess :=
  [.alwaysComb (.blockingAssign "a" (.ident "b")),
   .alwaysComb (.blockingAssign "b" (.ident "x"))]

#guard coreMemReactiveDependencyViol auditW3Processes == some "b"
#guard (coreMemCombDependencyViol
    { name := "auditW3", params := [], localParams := [], enums := [], decls := [],
      processes := auditW3Processes, generates := [] } []).isSome

private def auditW3bProcesses : List PProcess :=
  [.alwaysComb (.blockingAssign "t" (.ident "q")),
   .assign "t2" (.ident "t"),
   .alwaysImplicit (.blockingAssign "y" (.ident "t2"))]

#guard coreMemReactiveWrites auditW3bProcesses.head! == ["t"]
#guard coreMemReactiveReads auditW3bProcesses[2]! == ["t2"]
#guard coreMemSignalNames (.ident "t") == ["t"]
#guard coreMemAssignReactiveChainViol auditW3bProcesses == some "t2"

private def auditW3cProcesses : List PProcess :=
  [.alwaysComb (.blockingAssign "t" (.ident "q")),
   .assign "t2" (.ident "t"),
   .alwaysComb (.blockingAssign "y" (.ident "t2"))]

#guard coreMemAssignReactiveChainViol auditW3cProcesses == none

/-! A write in only one branch is not definite after the branch.  The
reactive guard must therefore retain a later read of that name as a
self-read, while two complete branches may establish the name before the
read (IEEE 1800-2023 §9.2.2.2.1). -/
private def auditW5Partial : PStmt :=
  .block [
    .ifStmt (.ident "c") (.blockingAssign "t" (.ident "a")) none,
    .blockingAssign "y" (.ident "t"),
    .blockingAssign "t" (.ident "b")]

#guard coreMemReactiveDependencyViol [.alwaysComb auditW5Partial] == some "t"

private def auditW5Complete : PStmt :=
  .block [
    .ifStmt (.ident "c") (.blockingAssign "t" (.ident "a"))
      (some (.blockingAssign "t" (.ident "b"))),
    .blockingAssign "y" (.ident "t"),
    .blockingAssign "t" (.ident "e")]

#guard coreMemReactiveDependencyViol [.alwaysComb auditW5Complete] == none

private def auditW5CaseComplete : PStmt :=
  .block [
    .caseStmt (.ident "s")
      [([.ident "a"], .blockingAssign "t" (.ident "a")),
       ([.ident "b"], .blockingAssign "t" (.ident "b"))]
      (some (.blockingAssign "t" (.ident "c"))) .normal .none,
    .blockingAssign "y" (.ident "t"),
    .blockingAssign "t" (.ident "e")]

private def auditW5CaseNoDefault : PStmt :=
  .block [
    .caseStmt (.ident "s")
      [([.ident "a"], .blockingAssign "t" (.ident "a"))]
      none .normal .none,
    .blockingAssign "y" (.ident "t"),
    .blockingAssign "t" (.ident "e")]

private def auditW5CasePartial : PStmt :=
  .block [
    .caseStmt (.ident "s")
      [([.ident "a"], .blockingAssign "t" (.ident "a")),
       ([.ident "b"], .blockingAssign "y" (.ident "b"))]
      (some (.blockingAssign "t" (.ident "c"))) .normal .none,
    .blockingAssign "y" (.ident "t"),
    .blockingAssign "t" (.ident "e")]

#guard coreMemCombSelfReadViol [.alwaysComb auditW5CaseComplete] == none
#guard coreMemCombSelfReadViol [.alwaysComb auditW5CaseNoDefault] == some "t"
#guard coreMemCombSelfReadViol [.alwaysComb auditW5CasePartial] == some "t"

#guard coreMemCombSelfReadViol
    [.alwaysComb (.block [
      .blockingAssign "y" (.ident "t"),
      .blockingAssign "t" (.ident "a")])] == some "t"
#guard coreMemCombSelfReadViol
    [.alwaysComb (.blockingAssign "y" (.ident "a"))] == none

/-! A fixed-bound procedural loop writes its target before a later read when
the bound is positive.  A zero-trip loop leaves the old-value read visible.
These names and values are neutral and exercise the environment-sensitive
flow used by the loader guard. -/
private def coreMemFlowGuardEnv (n : Int) : IEnv :=
  { nvals := [("N", (n, 32, false))],
    widths := [("comb", 1), ("c", 1), ("t", 4), ("x", 4), ("y", 4), ("a", 4), ("b", 4), ("d", 4),
      ("s", 4)],
    dims := [("s", [(3, 0)])] }

private def coreMemFlowGuardLoop : PStmt :=
  .forLoop "i" (.int 0)
    (.binary (.m0 .lt) (.genvarRef "i") (.paramRef "N" none))
    (.unary .inc (.genvarRef "i"))
    (.blockingAssign "a" (.int 0))

private def coreMemFlowGuardBody : PStmt :=
  .block [coreMemFlowGuardLoop, .blockingAssign "y" (.ident "a")]

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 3)
    [.alwaysComb coreMemFlowGuardBody] == none
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemFlowGuardBody] == none

/-! Guard rows for a direct self-read, a read after an incomplete branch,
    and distinct vector windows.  A whole-signal write establishes later reads,
    while a select write does not establish a read of another window. -/
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb (.blockingAssign "comb"
      (.binary (.m0 .xor) (.ident "comb") (.ident "a")))] == some "comb"

/-! A missing declaration width is a loud refusal input.  It must not be
    interpreted as a zero-width signal, because that would erase a real
    read/write overlap before the production loader has built its declaration
    table. -/
#guard coreMemCombSelfReadViolEnv { nvals := [], widths := [] }
    [.alwaysComb (.block [
      .blockingAssign "y" (.ident "t"),
      .blockingAssign "t" (.ident "a")])] == some "t"

private def coreMemFlowGuardBranchPartial : PStmt :=
  .block [
    .ifStmt (.ident "c")
      (.blockingAssign "t" (.ident "a")) none,
    .blockingAssign "y" (.ident "t"),
    .blockingAssign "t" (.ident "d")]

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemFlowGuardBranchPartial] == some "t"

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb (.ifStmt (.ident "c")
      (.blockingAssign "t" (.binary (.m0 .xor) (.ident "t") (.ident "a")))
      (some (.blockingAssign "t" (.ident "a"))))] == some "t"

private def coreMemFlowGuardLoopSelf : PStmt :=
  .forLoop "i" (.int 0)
    (.binary (.m0 .lt) (.genvarRef "i") (.paramRef "N" none))
    (.unary .inc (.genvarRef "i"))
    (.blockingAssign "a"
      (.binary (.m0 .xor) (.ident "a") (.ident "b")))

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 3)
    [.alwaysComb coreMemFlowGuardLoopSelf] == some "a"
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemFlowGuardLoopSelf] == none

private def coreMemFlowGuardBitsDistinct : PStmt :=
  .block [
    .blockingAssignL (.bitSel "t" (.int 0)) (.ident "a"),
    .blockingAssignL (.ident "y") (.bitSel (.ident "t") (.int 1)),
    .blockingAssignL (.bitSel "t" (.int 1)) (.ident "b")]

private def coreMemFlowGuardPartDistinct : PStmt :=
  .block [
    .blockingAssignL (.partSel "t" (.int 1) (.int 0)) (.ident "a"),
    .blockingAssignL (.ident "y") (.partSel (.ident "t") (.int 3) (.int 2)),
    .blockingAssignL (.partSel "t" (.int 3) (.int 2)) (.ident "b")]

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemFlowGuardBitsDistinct] == some "t"
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemFlowGuardPartDistinct] == some "t"
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb (.block [
      .blockingAssign "t" (.ident "a"),
      .blockingAssignL (.ident "y") (.bitSel (.ident "t") (.int 1))])] == none

private def coreMemFlowGuardOverlapSlice : PStmt :=
  .block [
    .blockingAssignL (.ident "y") (.partSel (.ident "t") (.int 1) (.int 0)),
    .blockingAssignL (.partSel "t" (.int 3) (.int 0)) (.ident "b")]

private def coreMemFlowGuardRuntimeIndex : PStmt :=
  .block [
    .blockingAssignL (.ident "y") (.ident "t"),
    .blockingAssignL (.bitSel "t" (.ident "i")) (.ident "b")]

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemFlowGuardOverlapSlice] == some "t"
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemFlowGuardRuntimeIndex] == some "t"

#guard coreMemBitPathViol? { pending := [("t", 0, 4)], written := [("t", 0, 4)], mayWritten := [("t", 0, 4)], conditions := [] } == some ("t", 0, 4)
#guard coreMemBitLhsWrites ⟨coreMemFlowGuardEnv 0, []⟩ (.bitSel "t" (.ident "i")) == [("t", 0, 0)]
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb (.block [
      .block [
        .blockingAssignL (.ident "y") (.ident "t"),
        .blockingAssignL (.partSel "t" (.int 3) (.int 2))
          (.partSel (.ident "t") (.int 2) (.int 2))],
      .blockingAssignL (.bitSel "t" (.ident "i")) (.ident "a")])] == some "t"

/-! Repeated control expressions retain one choice across loop iterations.
The false arm below never reaches `x = t` when `c` is false, and the true arm
writes the only subsequently read cell before `x = t`.  Combining the two
arms from different iterations would report a false self-read. -/
private def coreMemFlowGuardCorrelatedLoop : PStmt :=
  .block [
    .blockingAssign "x" (.int 0),
    .ifStmt (.ident "c")
      (.blockingAssignL (.bitSel "t" (.int 2)) (.bitSel (.ident "t") (.int 3))) none,
    .forLoop "i" (.int 0)
      (.binary (.m0 .lt) (.genvarRef "i") (.int 2))
      (.unary .inc (.genvarRef "i"))
      (.ifStmt (.ident "c")
        (.blockingAssign "x" (.ident "t"))
        (some (.blockingAssignL (.partSel "t" (.int 2) (.int 2))
          (.partSel (.ident "t") (.int 1) (.int 1)))))]

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 2)
    [.alwaysComb coreMemFlowGuardCorrelatedLoop] == some "t"
#guard coreMemCombSelfReadViolEnv { nvals := [], widths := [("c", 1), ("i", 32), ("t", 4), ("a", 4), ("x", 4)] }
    [.alwaysComb (.block [
      .ifStmt (.ident "c") (.blockingAssignL (.bitSel "t" (.int 2)) (.bitSel (.ident "t") (.int 3))) none,
      .forLoop "i" (.int 0) (.binary (.m0 .lt) (.genvarRef "i") (.int 2)) (.unary .inc (.genvarRef "i"))
        (.ifStmt (.ident "c") (.blockingAssignL (.ident "x") (.ident "t"))
          (some (.blockingAssignL (.partSel "t" (.int 2) (.int 2)) (.partSel (.ident "t") (.int 1) (.int 1)))))
    ])] == some "t"

/-! Distinct concrete cells in an unpacked or packed array are independent for
the `always_comb` self-read admission rule.  The same cell remains a refusal.
IEEE 1800-2023 §9.2.2.2.1 applies to the written variable element, rather than
the array's root name. -/
private def coreMemWindowReadBody : PStmt :=
  .blockingAssignL (.arrayElem "s" [.int 1]) (.arrayElem "s" [.int 0])

private def coreMemWindowSelfReadBody : PStmt :=
  .blockingAssignL (.arrayElem "s" [.int 0]) (.arrayElem "s" [.int 0])

#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemWindowReadBody] == none
#guard coreMemCombSelfReadViolEnv (coreMemFlowGuardEnv 0)
    [.alwaysComb coreMemWindowSelfReadBody] == some "s"

#guard coreMemLatchSelfReadViol
    [.alwaysLatch (.block [
      .ifStmt (.ident "en")
        (.block [
          .blockingAssign "y" (.ident "t"),
          .blockingAssign "t" (.ident "a")]) none])] == some "t"
#guard coreMemLatchSelfReadViol
    [.alwaysLatch (.block [
      .blockingAssign "y" (.ident "t"),
      .ifStmt (.ident "en") (.blockingAssign "t" (.ident "a")) none])] == some "t"

#guard !coreMemHasTimeZeroWriter
    [.alwaysFFR "clk" "rst_n" (.blockingAssign "q" (.ident "d")) false]
#guard coreMemHasTimeZeroWriter
    [.assign "clk" (.ident "d")]

private def auditPreemptiveProcesses : List PProcess :=
  [.alwaysComb (.block [
      .blockingAssign "q" (.ident "a"),
      .blockingAssign "r" (.ident "q")]),
   .assign "z" (.ident "q")]

#guard coreMemPreemptiveBlockingViol auditPreemptiveProcesses
#guard (coreMemPreemptiveBlockingViolReport
    { name := "auditPreemptive", params := [], localParams := [], enums := [], decls := [],
      processes := auditPreemptiveProcesses, generates := [] } []).isSome

/-! An any-change event observes the complete four-state vector, while an
edge event uses its LSB (§9.4.2).  A change in a higher bit must therefore
fire `@*` even when bit 0 is unchanged. -/
#guard coreMemEventFires
    [("v", LVec.ofNat 2 0)] [("v", LVec.ofNat 2 2)]
    { signal := "v", edge := .any }
#guard !(coreMemEventFires
    [("v", LVec.ofNat 2 0)] [("v", LVec.ofNat 2 2)]
    { signal := "v", edge := .posedge })
#guard coreMemEventFires
    [("v", ⟨#[.l0, .lx]⟩)] [("v", ⟨#[.l0, .lz]⟩)]
    { signal := "v", edge := .any }

private def auditW4Processes : List PProcess :=
  [.assignL (.arrayElem "m4" [.int 0]) (.arrayElem "m3" [.int 0]),
   .assignL (.arrayElem "m3" [.int 0]) (.arrayElem "m2" [.int 0]),
   .assignL (.arrayElem "m2" [.int 0]) (.arrayElem "m1" [.int 0]),
   .assignL (.arrayElem "m1" [.int 0]) (.ident "x")]

#guard coreMemPAssignMemoryTopoB auditW4Processes

private def aggregateSmokeDecl : PDecl :=
  { name := "source", type := .unrecoverable none, isInput := true,
    aggregate? := some (.struct [
      ("words", .array (.int 0) (.int 1) (.struct [
        ("value", .scalar (.packed [⟨.int 3, .int 0⟩] none) false false)]))]) }

private def aggregateSmokeDesign : PDesign :=
  { name := "aggregate_smoke", params := [], localParams := [], enums := [],
    decls := [aggregateSmokeDecl,
      { name := "y", type := .packed [⟨.int 3, .int 0⟩] none, isOutput := true }],
    processes := [.alwaysComb (.blockingAssign "y"
      (.aggregateMember "source"
        [(some "words", none), (none, some (.int 0)), (some "value", none)]))],
    generates := [] }

#guard LeanModels.Sv.PExpr.hasAggregateMember
    (.aggregateMember "source" [(some "words", none), (none, some (.int 0))])
#guard LeanModels.Sv.PExpr.hasAggregateMember
    (.binary (.m0 .add) (.ident "x") (.aggregateMember "source" []))

#guard match PDesign.instantiateCoreMem aggregateSmokeDesign [] with
  | .ok E => match E.initialState with
    | .ok st => match E.evalExpr E.env E.elems st none
        (.aggregateMember "source"
          [(some "words", none), (none, some (.int 0)), (some "value", none)]) with
      | .ok value => value.toBinString == "xxxx"
      | _ => false
    | _ => false
  | _ => false

private def auditW5Processes : List PProcess :=
  [.alwaysComb (.blockingAssign "g" (.unary (.m0 .bnot) (.ident "k"))),
   .alwaysFF "g" (.nbaAssign "seen" (.lit (.ofNat 1 1)))]

#guard coreMemFirstTimeZeroEventSource
    (coreMemEventSources auditW5Processes) auditW5Processes == some "g"
#guard (coreMemTimeZeroEventSourceViol
    { name := "auditW5", params := [], localParams := [], enums := [], decls := [],
      processes := auditW5Processes, generates := [] } []).isSome

private def auditEdgeAssignProcesses : List PProcess :=
  [.assign "w" (.ident "a"),
   .alwaysFF "clk" (.blockingAssign "a" (.ident "d")),
   .alwaysFF "clk" (.nbaAssign "b" (.ident "w"))]

#guard (coreMemReadNamesThroughAssign auditEdgeAssignProcesses 32 ["w"]).contains "a"
#guard coreMemEdgeBlockingReadRaceThroughAssign auditEdgeAssignProcesses

private def auditEdgeAssignBitSelectProcesses : List PProcess :=
  [.assignL (.bitSel "w" (.int 0)) (.ident "a"),
   .alwaysFF "clk" (.blockingAssign "a" (.ident "d")),
   .alwaysFF "clk" (.nbaAssign "b" (.bitSel (.ident "w") (.int 0)))]

#guard coreMemEdgeBlockingReadRaceThroughAssign auditEdgeAssignBitSelectProcesses

private def auditEdgeCombDriverProcesses : List PProcess :=
  [.alwaysComb (.blockingAssign "w" (.ident "a")),
   .alwaysFF "clk" (.blockingAssign "a" (.ident "d")),
   .alwaysFF "clk" (.nbaAssign "b" (.ident "w"))]

#guard coreMemReadNamesThroughDrivers auditEdgeCombDriverProcesses 32 ["w"] |>.contains "a"
#guard coreMemEdgeBlockingReadRaceThroughAssign auditEdgeCombDriverProcesses

private def auditSameRegionEventWriterDesign : PDesign :=
  { name := "audit_same_region_event_writer", params := [], localParams := [], enums := [],
    decls := [],
    processes :=
      [.alwaysImplicit (.blockingAssign "g" (.ident "g")),
       .alwaysEvent [{ signal := "g", edge := .posedge }]
         (.nbaAssign "q" (.ident "d"))], generates := [] }

private def auditPropagatedEventWriterDesign : PDesign :=
  { name := "audit_propagated_event_writer", params := [], localParams := [], enums := [],
    decls := [],
    processes :=
      [.assign "g" (.ident "clk"),
       .alwaysEvent [{ signal := "g", edge := .posedge }]
         (.nbaAssign "q" (.ident "d"))], generates := [] }

#guard (coreMemEdgeBlockingReadRaceViol auditPropagatedEventWriterDesign []).isNone
#guard (coreMemEdgeBlockingReadRaceViol auditSameRegionEventWriterDesign []).isSome

private def auditEventSelfWriteProcesses : List PProcess :=
  [.alwaysEvent [{ signal := "a", edge := .any }, { signal := "t", edge := .any }]
    (.block [.blockingAssign "y" (.ident "t"), .blockingAssign "t" (.ident "a")])]

private def auditEventSelfWriteNbaProcesses : List PProcess :=
  [.alwaysEvent [{ signal := "a", edge := .any }, { signal := "t", edge := .any }]
    (.block [.blockingAssign "y" (.ident "t"), .nbaAssign "t" (.ident "a")])]

#guard coreMemEventSelfReadViol auditEventSelfWriteProcesses == some "t"
#guard coreMemEventSelfReadViol auditEventSelfWriteNbaProcesses == none

private def auditEventMultipleWriteProcesses : List PProcess :=
  [.alwaysFF "clk" (.blockingAssign "a" (.ident "d")),
   .alwaysFF "clk" (.nbaAssign "a" (.ident "e"))]

#guard coreMemEdgeMultipleWrite auditEventMultipleWriteProcesses
#guard (coreMemEdgeMultipleWriteViol
    { name := "auditEventMultipleWrite", params := [], localParams := [], enums := [], decls := [],
      processes := auditEventMultipleWriteProcesses, generates := [] } []).isSome

private def auditEventMultipleWriteOppositeEdges : List PProcess :=
  [.alwaysFF "clk" (.blockingAssign "a" (.ident "d")),
   .alwaysFFNegedge "clk" (.blockingAssign "a" (.ident "e"))]

#guard !(coreMemEdgeMultipleWrite auditEventMultipleWriteOppositeEdges)
#guard !coreMemHasCommonEventSource
    auditEventMultipleWriteOppositeEdges[0]! auditEventMultipleWriteOppositeEdges[1]!

/-! ## The start of a run (issue 13)

IEEE 1800-2023 and the decided row protocol: at time zero every initial
process, declaration initializer, continuous assignment and always_comb runs
from the initial values (§§6.8, 9.2.2.2.2, 10.3; `initialState`), and every
input is still x.  Clock and reset inputs (the input ports a process waits on
with an edge or event control) stay x until a preamble drives each one, in its
own action at a later time, to its inactive level: 0 for a `posedge` or level
event, 1 for a `negedge` (§9.4.2; the first process naming the input decides).
Each preamble change is an ordinary input change that `step` processes as an
event (x->0 is itself a negedge).  So no input changes at time zero, and an
input edge cannot coincide with the always_comb time-zero activation.  After the
start, a row (harness/sv/runner_ecanon.lean) is one update of all data inputs
(one `step`, decided 2026-11-30: the data action is a single update event),
then each other edge input in its own action, then the clock.  `extra`
names further edge inputs a caller drives (a row clock no process names). -/

/-- The edge-qualified inputs a process waits on, with `true` for a negedge (the
level it departs from is 1) and `false` for a posedge.  Level events (`@(a)`)
are not edge inputs: such inputs are data and move in the row's data update. -/
def CoreMemProc.edgeInputSpecs : CoreMemProc → List (String × Bool)
  | .edge p =>
      (p.clock, p.edge == .negedge) ::
        match p.reset with
        | none => []
        | some r => [(r, !p.resetHigh)]
  | .event events _ =>
      -- An `edge` member names both polarities (§9.4.2), so it has no inactive level.
      (events.filter (fun e => e.edge != .any)).flatMap fun e =>
        if e.edge == .both then [(e.signal, false), (e.signal, true)]
        else [(e.signal, e.edge == .negedge)]
  | _ => []

/-- The preamble (decision 2026-12-01): every input port that appears with an
edge qualifier in some event control, once, in declaration order, at the level its
edge departs from, taken over ALL event controls naming it (posedge 0, negedge 1).
An input named with both polarities has no inactive level: its start level is an
environment choice the stimulus must declare in `declared`; without a declaration
the preamble refuses, naming the input.  `extra` adds edge inputs no process names
(a row clock); `declared` overrides nothing else. -/
def CoreMemDesign.edgeInputLevels (E : CoreMemDesign) (extra : List (String × Bool) := [])
    (declared : List (String × LVec) := []) : Res (List (String × LVec)) := do
  let discovered := E.processes.toList.flatMap CoreMemProc.edgeInputSpecs
  let discovered := discovered ++ extra.filter (fun x => !discovered.any (·.1 == x.1))
  let inputs := (E.scalar.decls.toList.filter (·.isInput)).map (·.name)
  let names := (discovered.map (·.1)).eraseDups.filter inputs.contains
  let declNames := E.scalar.decls.toList.map (·.name)
  let rank := fun (name : String) => declNames.findIdx? (· == name) |>.getD declNames.length
  let sorted := names.toArray.qsort (fun a b => rank a < rank b) |>.toList
  sorted.mapM fun name =>
    let pols := (discovered.filter (·.1 == name)).map (·.2)
    if pols.all id then .ok (name, LVec.ofNat 1 1)
    else if pols.all (· == false) then .ok (name, LVec.ofNat 1 0)
    else match declared.find? (·.1 == name) with
      | some (_, v) => .ok (name, v)
      | none => .unsupported s!"Preamble:start-level: input '{name}' appears with both posedge and negedge (or with `edge`), so it has no inactive level; the stimulus must declare its start level"

/-- Apply the preamble, one input per action. -/
def CoreMemDesign.preamble (E : CoreMemDesign) :
    CoreMemState → List (String × LVec) → Res CoreMemState
  | st, [] => .ok st
  | st, (name, value) :: rest => do
      let st' ← E.step st (SvState.set [] name value)
      E.preamble st' rest

def CoreMemDesign.preambleRoute (E : CoreMemDesign) :
    CoreMemState → List (String × LVec) → Res CoreMemState
  | st, [] => .ok st
  | st, (name, value) :: rest => do
      let st' ← E.stepRoute st (SvState.set [] name value)
      E.preambleRoute st' rest

/-- Admission of the always @* bodies (issue 13 round 6, no admission widening): each body
is executed once on the time-zero state and the result discarded, so a construct canonical E
cannot evaluate refuses loudly where master, which ran the same body as an always_comb at
time zero, refused.  Nothing else changes. -/
def CoreMemDesign.implicitAdmission (E : CoreMemDesign) (st : CoreMemState) : Res Unit :=
  E.processes.toList.foldlM (init := ()) fun _ p => match p with
    | .implicit body => do
        let _ ← E.execImplicitStmt E.env E.elems st body
        pure ()
    | _ => pure ()

/-- The state a run starts from: time zero, then the edge-input preamble. -/
def CoreMemDesign.startState (E : CoreMemDesign) (extra : List (String × Bool) := [])
    (declared : List (String × LVec) := []) : Res CoreMemState := do
  let st ← E.initialState
  E.implicitAdmission st
  let levels ← E.edgeInputLevels extra declared
  E.preamble st levels

def CoreMemDesign.startStateRoute (E : CoreMemDesign) (extra : List (String × Bool) := [])
    (declared : List (String × LVec) := []) : Res CoreMemState := do
  let st ← E.initialState
  E.implicitAdmission st
  let levels ← E.edgeInputLevels extra declared
  E.preambleRoute st levels

end LeanModels.Sv.Kernel

#print axioms LeanModels.Sv.Kernel.CoreMemDesign.step
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.execScalarTarget_bitSel_eq_old
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.execScalarTarget_arrayElem_eq_old
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.settleAssignAt_eq_V0
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.settleAssignAt_eq_beforeArrayBitSel
