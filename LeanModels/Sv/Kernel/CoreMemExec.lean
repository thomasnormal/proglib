import LeanModels.Sv.Kernel.Core1Elab
import LeanModels.Sv.Kernel.AggregateBridge
import LeanModels.Sv.Kernel.MemElab
import LeanModels.Sv.Loop2
import LeanModels.Sv.Plusargs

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
deriving Inhabited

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
/-- IEEE 1800-2023 §20.10 severity tasks report diagnostics outside the
canonical design state.  Their source-shaped nodes are retained as loud
metadata, and the memory executor carries them as state-preserving no-ops.
`$fatal` is deliberately excluded because it terminates simulation. -/
def isSimulationSeverityTask (kind : String) : Bool :=
  kind == "SysCall:$error" || kind == "SysCall:$warning" || kind == "SysCall:$info"

/-- Status emitted by the ordinary route when a design retains simulation-only
severity nodes. The diagnostic stream is outside `CoreMemState`. -/
private partial def severityStmt : PStmt → Bool
  | .unsupported kind _ => isSimulationSeverityTask kind
  | .ifStmt _ yes no => severityStmt yes || (no.map severityStmt |>.getD false)
  | .block body => body.any severityStmt
  | .forLoop _ _ _ _ body => severityStmt body
  | .caseStmt _ items d _ _ => items.any (fun (_, body) => severityStmt body) || (d.map severityStmt |>.getD false)
  | _ => false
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
      if isSimulationSeverityTask kind then coreMemSupportedB rest else false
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
            some (instExpr2 E.env E.elems (some width) value)
        | none => none
    | _ => none

def coreMemTypeWidth (env : IEnv) (ty : PType) : Except String Nat :=
  match closeTypeCalls env ty with
  | .error e => .error e
  | .ok ty' => if env.exactLoops then ty'.widthExact env else ty'.width env

def coreMemGenvarSeq (env : IEnv) (g : String) (bound : PExpr) (δ : Int)
    (iterFuel : Nat) (i0 : Int) : Res (List Int) :=
  if env.exactLoops then genvarSeqExact env g bound δ iterFuel i0
  else genvarSeq env g bound δ iterFuel i0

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
          | .lit _ => .ok tail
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

def coreMemEventFires (old new : SvState) (e : CoreMemEvent) : Bool :=
  match e.edge with
  | .any => SvState.lookup old e.signal != SvState.lookup new e.signal
  | .posedge => isPosedge (SvState.bit0 old e.signal) (SvState.bit0 new e.signal)
  | .negedge => isNegedge (SvState.bit0 old e.signal) (SvState.bit0 new e.signal)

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

def coreMemLhsParts : PLhs → List PLhs
  | .concat parts => parts.flatMap coreMemLhsParts
  | lhs => [lhs]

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
      target.contains "." && coreMemInputPortB d source
  | .assignL (.ident target) (.ident source) =>
      target.contains "." && coreMemInputPortB d source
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

def coreMemNetDriverAllowed (md : PNetMetadata) (generated : List PProcess) : Bool :=
  !md.driverRecords.isEmpty &&
    md.driverRecords.all (fun r =>
      r.bounds == (0, Int.ofNat md.width - 1) &&
        r.ownerKind == "ContinuousAssignSymbol" && r.generated && r.source == md.name) &&
    generated.any (fun p => match p with
      | .assign target _ => target == md.name
      | .assignL (.ident target) _ => target == md.name
      | _ => false)

def coreMemResolvedNetNames (d : PDesign) (generated : List PProcess) : List String :=
  d.netMetadata.filterMap fun md =>
    if md.driverRecords.length > 1 && coreMemNetDriverAllowed md generated then some md.name else none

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

def coreMemGeneratedName (scope : CoreMemScope) (name : String) : String :=
  let name := coreMemSubstName scope name
  match scope.genLabels with
  | [] => name
  | labels =>
      if !scope.generatedDecls.contains name then name
      else if labels.any (fun (g, _) => name.startsWith (g ++ "[")) then
        labels.foldl (fun acc (g, v) =>
          acc.replace (g ++ "[0]") (g ++ "[" ++ toString v ++ "]")) name
      else labels.reverse.foldl
        (fun acc (g, v) => g ++ "[" ++ toString v ++ "]." ++ acc) name

def coreMemScopedName (scope : CoreMemScope) (name : String) : String :=
  coreMemGeneratedName scope name

@[simp] theorem coreMemScopedName_empty (name : String) :
    coreMemScopedName ({ } : CoreMemScope) name = name := by
  rfl

def coreMemLeafName (name : String) : String :=
  (name.splitOn ".").getLastD name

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
  | .ident n => match scope.genLabels with
      | [] => .ident n
      | _ => .ident (coreMemGeneratedName scope n)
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
      match evalConstInt env' initE, stepDelta g step with
      | .ok i0, .ok δ => do
          let vs ← coreMemGenvarSeq env' g bound δ iterFuel i0
          vs.foldlM (init := []) fun acc v => do
            let labelName : String := label.getD ""
            let labels := (labelName, v) :: scope.genLabels
            let scope0 := { scope with genvars := (g, v) :: scope.genvars }
            let scope1 := { scope0 with genLabels := labels }
            let scope' := { scope1 with generatedDecls :=
              coreMemDirectGeneratedDeclNames body ++ scope.generatedDecls }
            let (ds, _) ← coreMemGeneratedDeclsList env iterFuel scope' body
            .ok (acc ++ ds)
      | .error e, _ => .unsupported s!"generate for: {e}"
      | _, .error e => .unsupported s!"generate for: {e}"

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
      match evalConstInt env' initE, stepDelta g step with
      | .ok i0, .ok δ => do
          let vs ← coreMemGenvarSeq env' g bound δ iterFuel i0
          vs.foldlM (init := []) fun acc v => do
            let labelName : String := label.getD ""
            let labels := (labelName, v) :: scope.genLabels
            let scope0 := { scope with genvars := (g, v) :: scope.genvars }
            let scope1 := { scope0 with genLabels := labels }
            let scope' := { scope1 with generatedDecls :=
              coreMemDirectGeneratedDeclNames body ++ scope.generatedDecls }
            let (ps, _) ← coreMemExpandList env iterFuel scope' body
            .ok (acc ++ ps)
      | .error e, _ => .unsupported s!"generate for: {e}"
      | _, .error e => .unsupported s!"generate for: {e}"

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

def coreMemEdgeBlockingReadRaceViol (d : PDesign) (generated : List PProcess) :
    Option (String × String) :=
  let allProcesses := d.processes ++ generated
  if coreMemEdgeBlockingReadRaceThroughAssign allProcesses then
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
      (subjectReads ++ itemReads.1 ++ defaultReads, written)
  | .unsupported _ _ => ([], written)

def coreMemStmtReadBeforeWritesListFrom (written : List String) : List PStmt → List String × List String
  | [] => ([], written)
  | stmt :: rest =>
      let (reads, written') := coreMemStmtReadBeforeWritesFrom written stmt
      let (restReads, restWritten) := coreMemStmtReadBeforeWritesListFrom written' rest
      (reads ++ restReads, restWritten)

def coreMemCaseReadBeforeWritesFrom (written : List String) :
    List (List PExpr × PStmt) → List String × List String
  | [] => ([], written)
  | item :: rest =>
      let patternReads := (coreMemSignalNamesList item.1).filter (fun n => !written.contains n)
      let (bodyReads, bodyWrites) := coreMemStmtReadBeforeWritesFrom written item.2
      let (restReads, restWrites) := coreMemCaseReadBeforeWritesFrom written rest
      (patternReads ++ bodyReads ++ restReads, bodyWrites ++ restWrites)

end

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

/-! A parser-native dynamic unpacked-array assignment target is retained as an
`AssignmentExpression:target` statement when Slang cannot lower its target
window. The canonical E process evaluator has no dynamic memory-target
operation and previously treated this statement as an empty activation,
returning x for every downstream read. Refuse the parser node at admission
instead of allowing that silent approximation (IEEE 1800-2023 §§11.5.1 and
10.3). -/
mutual
def coreMemDynamicArrayTargetStmt : PStmt → Bool
  | .unsupported kind _ => kind == "AssignmentExpression:target"
  | .ifStmt _ yes none => coreMemDynamicArrayTargetStmt yes
  | .ifStmt _ yes (some no) =>
      coreMemDynamicArrayTargetStmt yes || coreMemDynamicArrayTargetStmt no
  | .block body => coreMemDynamicArrayTargetStmtList body
  | .forLoop _ _ _ _ body => coreMemDynamicArrayTargetStmt body
  | .caseStmt _ items none _ _ => coreMemDynamicArrayTargetCase items
  | .caseStmt _ items (some defaultBody) _ _ =>
      coreMemDynamicArrayTargetCase items || coreMemDynamicArrayTargetStmt defaultBody
  | _ => false

def coreMemDynamicArrayTargetStmtList : List PStmt → Bool
  | [] => false
  | stmt :: rest => coreMemDynamicArrayTargetStmt stmt || coreMemDynamicArrayTargetStmtList rest

def coreMemDynamicArrayTargetCase : List (List PExpr × PStmt) → Bool
  | [] => false
  | item :: rest => coreMemDynamicArrayTargetStmt item.2 || coreMemDynamicArrayTargetCase rest
end

def coreMemDynamicArrayTargetViol : List PProcess → Bool
  | [] => false
  | .alwaysComb body :: rest =>
      coreMemDynamicArrayTargetStmt body || coreMemDynamicArrayTargetViol rest
  | .alwaysImplicit body :: rest =>
      coreMemDynamicArrayTargetStmt body || coreMemDynamicArrayTargetViol rest
  | _ :: rest => coreMemDynamicArrayTargetViol rest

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
def coreMemLatchSelfReadViol : List PProcess → Option String
  | [] => none
  | (.alwaysLatch body) :: rest =>
      let reads := (coreMemStmtReadBeforeWritesFrom [] body).1
      let writes := coreMemStmtWrites body
      match reads.find? (fun name => writes.contains name) with
      | some name => some name
      | none => coreMemLatchSelfReadViol rest
  | _ :: rest => coreMemLatchSelfReadViol rest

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


def PDesign.instantiateCoreMemFrom (envI : IEnv) (d : PDesign) (args : List Int)
    (iterFuel : Nat := 4096) : Res CoreMemDesign := do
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
    let env1 ← bindLocals env0 d.localParams
    let env2 ← bindEnums env1 d.enums
    let pws ← typedParamWidthsE env2
      (d.params.map (fun p => (p.name, p.type?))
        ++ d.localParams.map (fun lp => (lp.name, lp.type?)))
    let env2 := { env2 with pwidths := pws }
    let env2 := { env2 with dims := dimTableFast env2 d.decls }
    let _ ← match d.twoStateSignedWidthRefusal env2 with
      | some msg => Res.unsupported msg
      | none => .ok ()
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
      let env2 := { env2 with dims := dimTableFast env2 (d.decls ++ generatedDecls) }
      let (generatedRaw, _) ← coreMemExpandList env2 iterFuel {} d.generates
      let allForNet := d.processes ++ generatedRaw
      let generated := coreMemDropGeneratedNetMarkers d generatedRaw
      let generatedMetadataOk := d.netMetadata.all (fun md =>
        !md.generated || !sourceNames.contains md.name ||
          coreMemNetMetadataAllowed md || coreMemNetDriverAllowed md allForNet)
      if !generatedMetadataOk then
        .unsupported "NetSymbol:net-z:generate: generated net metadata does not prove a supported §6.6 net shape"
      else match coreMemPrimitiveDerivedStartupViol d generated with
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
          | none => match coreMemInputEdgeWithCombTimeZeroViol d generated with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none => match coreMemPreemptiveBlockingViolReport d generated with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none => match coreMemTimeZeroEventSourceViol d generated with
          | some (kind, msg) => .unsupported s!"{kind}: {msg}"
          | none =>
            let allProcesses := d.processes ++ generated
            if coreMemDynamicArrayTargetViol allProcesses then
              .unsupported "AssignmentExpression:target: IEEE 1800-2023 §§11.5.1 and 10.3: dynamic unpacked-array assignment target is outside canonical E's memory-target evaluator"
            else match coreMemCombSelfReadViol allProcesses with
            | some name =>
                .unsupported s!"AlwaysComb:self-read: 9.2.2.2.1: always_comb reads '{name}' before writing it; canonical E refuses the simulator-dependent startup value"
            | none =>
              match coreMemLatchSelfReadViol allProcesses with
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
              let decls0 ← buildScalarDecls1 env2 (d.decls ++ generatedDecls ++ localDecls)
              let inputNames := (d.decls ++ generatedDecls ++ localDecls).filterMap fun pd =>
                if pd.isInput then some pd.name else none
              let allDecls := d.decls ++ generatedDecls ++ localDecls
              let _ ← (match coreMemSignalInitializerDeclName inputNames allDecls with
                | some _ => .unsupported
                    "Initializer:signal-dependent: canonical E does not model time-zero ordering for a static initializer that reads an input (IEEE 1800-2023 §§4.7 and 6.8)"
                | none => .ok () : Res Unit)
              let declInitializers ← coreMemDeclInitializers env2 allDecls
              let decls := decls0 ++ (coreMemNetDecls d allForNet).filter
                (fun dc => !sourceNames.contains dc.name)
              let elementDecls := sourceDecls.filter (fun pd => pd.aggregate?.isNone)
              let elems ← buildElemsCalls env2 elementDecls
              let envP := { env2 with widths := decls.map (fun dc => (dc.name, dc.width)) }
              let memories ← buildMemDecls1 envP (d.decls ++ generatedDecls) 0
              let aggregates ← buildAggDecls1 envP (d.decls ++ generatedDecls) 0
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
                      regionOrderGuard := coreMemBlockingDerivedClockViol d generated }
                .ok { result with compiledAssigns := result.compileAssigns }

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

def coreMemExternalReadExprs (body : PStmt) : List PExpr :=
  let locals := coreMemAutomaticNames body
  (coreMemStmtReadExprs body).filter fun expr =>
    match expr with
    | .ident name => !locals.contains name
    | _ => true

/-! IEEE 1800-2023 §9.2.2.2.1 removes variables written by an
`always_comb` body from that block's implicit sensitivity list.  Keep this
separate from the raw `always @*` read set above: §9.4.2.2 includes the
variables read by an implicit event control, while `always_comb` deliberately
does not re-arm on its own writes. -/
def coreMemCombExternalReadExprs (body : PStmt) : List PExpr :=
  let locals := coreMemAutomaticNames body
  let writes := coreMemStmtWrites body
  (coreMemStmtReadExprs body).filter fun expr =>
    match expr with
    | .ident name => !locals.contains name && !writes.contains name
    | _ => true


/-! The ordinary E entry is defined after the source-shaped sensitivity
walkers so its derived cache is built once at instantiation, never in a cycle.
The source nodes remain in `CoreMemProc`; this is an evaluator cache only. -/

def CoreMemDesign.compileCombReads (E : CoreMemDesign) :
    Array (Option (List Expr2)) :=
  E.processes.map fun p =>
    match p with
    | .comb body =>
        let reads := coreMemCombExternalReadExprs body
        if reads.all (fun e => !LeanModels.Sv.PExpr.hasMemoryRead e &&
            !LeanModels.Sv.PExpr.hasFunctionCall e) then
          some (reads.map (instExpr2 E.env E.elems none))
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

def PDesign.instantiateE2 (d : PDesign) (args : List Int) (iterFuel : Nat := 4096) :
    Res CoreMemDesign :=
  PDesign.instantiateCoreMem d args iterFuel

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

def CoreMemDesign.evalFunctionArgs (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : List PDecl → List PExpr → Res (List LVec)
  | [], [] => .ok []
  | formal :: formals, actual :: actuals => do
      let width ← match formal.type.width env with
        | .ok w => .ok w
        | .error msg => .unsupported s!"function formal '{formal.name}': {msg}"
      let value ← E.evalScalarLocals env elems st (some width) locals actual
      let value := if formal.isSigned then value.resizeSigned width else value.resizeU width
      let rest ← E.evalFunctionArgs env elems st locals formals actuals
      .ok (value :: rest)
  | _ :: _, [] | [], _ :: _ => .unsupported "CallExpression:user-function:arity"

/-! Runtime execution for the retained function-body nodes.  These helpers
keep the source `PFnStmt` tree intact and use the ordinary four-state scalar
evaluator for each expression, so unknown actuals follow the same runtime
operator rules as the caller.  The subset is deliberately explicit. -/

inductive RuntimeFnFlow where
  | normal (locals : SvState)
  | returned (value : LVec)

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
  evalPure2 (locals ++ E.scalar.view st.scalar)
    (instExpr2 env elems ctx (runtimeFnSubst locals e))

mutual

def CoreMemDesign.execRuntimeFnStmt (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → PFnStmt → Res RuntimeFnFlow
  | 0, _, _ => .timeout
  | fuel + 1, locals, .decl name ty _ two init => do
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
  | _, _, .unsupported kind text => .unsupported s!"{kind}: {text}"

def CoreMemDesign.execRuntimeFnCasePatterns (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → LVec → Nat →
    List PExpr → Res Bool
  | 0, _, _, _, _ => .timeout
  | _ + 1, _, _, _, [] => .ok false
  | fuel + 1, locals, subject, width, pattern :: rest => do
      let value ← E.evalRuntimeFnExpr env elems st locals (some width) pattern
      let matched ← evalMemBin .ceq subject value
      if matched.condTrue then .ok true
      else E.execRuntimeFnCasePatterns env elems st fuel locals subject width rest

def CoreMemDesign.execRuntimeFnCase (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → LVec → Nat →
    List (List PExpr × PFnStmt) → Option PFnStmt → Res RuntimeFnFlow
  | 0, _, _, _, _, _ => .timeout
  | fuel + 1, locals, _, _, [], default? =>
      match default? with
      | some body => E.execRuntimeFnStmt env elems st fuel locals body
      | none => .ok (.normal locals)
  | fuel + 1, locals, subject, width, (patterns, body) :: rest, default? => do
      let matched ← E.execRuntimeFnCasePatterns env elems st fuel locals subject width patterns
      if matched then E.execRuntimeFnStmt env elems st fuel locals body
      else E.execRuntimeFnCase env elems st fuel locals subject width rest default?

def CoreMemDesign.execRuntimeFnStmts (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (fuel : Nat) (locals : SvState) :
    List PFnStmt → Res RuntimeFnFlow
  | [] => .ok (.normal locals)
  | stmt :: rest => do
      match ← E.execRuntimeFnStmt env elems st fuel locals stmt with
      | .returned value => .ok (.returned value)
      | .normal locals => E.execRuntimeFnStmts env elems st fuel locals rest

def CoreMemDesign.execRuntimeFnLoop (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → SvState → PExpr → List PFnStmt → PFnStmt → Res RuntimeFnFlow
  | 0, _, _, _, _ => .timeout
  | fuel + 1, locals, cond, step, body => do
      let cv ← E.evalRuntimeFnExpr env elems st locals (some 1) cond
      if !cv.condTrue then .ok (.normal locals)
      else match ← E.execRuntimeFnStmt env elems st fuel locals body with
        | .returned value => .ok (.returned value)
        | .normal locals =>
            match ← E.execRuntimeFnStmts env elems st fuel locals step with
            | .returned value => .ok (.returned value)
            | .normal locals => E.execRuntimeFnLoop env elems st fuel locals cond step body

end

mutual

partial def PExpr.hasFunctionNamed (name : String) : PExpr → Bool
  | .functionCall callee args => callee == name || args.any (PExpr.hasFunctionNamed name)
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a
  | .sysCall _ a | .reduce _ a | .cast _ a => PExpr.hasFunctionNamed name a
  | .binary _ a b => PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .ternary c a b => PExpr.hasFunctionNamed name c ||
      PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .concat xs => xs.any (PExpr.hasFunctionNamed name)
  | .bitSel a b | .repl a b => PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .partSel a b c => PExpr.hasFunctionNamed name a ||
      PExpr.hasFunctionNamed name b || PExpr.hasFunctionNamed name c
  | .arrayElem _ xs => xs.any (PExpr.hasFunctionNamed name)
  | .arrayPart _ xs _ a b => xs.any (PExpr.hasFunctionNamed name) ||
      PExpr.hasFunctionNamed name a || PExpr.hasFunctionNamed name b
  | .lit _ | .ident _ | .paramRef .. | .genvarRef _ | .enumRef .. | .int _
  | .typeBits .. | .fill _ | .aggregateMember .. | .packageAggElem .. | .unsupported .. => false

partial def PFnStmt.hasFunctionNamed (name : String) : PFnStmt → Bool
  | .decl _ _ _ _ init => init.map (PExpr.hasFunctionNamed name) |>.getD false
  | .assign _ value => PExpr.hasFunctionNamed name value
  | .incDec .. => false
  | .ifStmt cond yes no => PExpr.hasFunctionNamed name cond ||
      PFnStmt.hasFunctionNamed name yes || (no.map (PFnStmt.hasFunctionNamed name)).getD false
  | .caseStmt subject items default? => PExpr.hasFunctionNamed name subject ||
      items.any (fun (patterns, body) => patterns.any (PExpr.hasFunctionNamed name) ||
        PFnStmt.hasFunctionNamed name body) || (default?.map (PFnStmt.hasFunctionNamed name)).getD false
  | .forLoop init cond step body => init.any (PFnStmt.hasFunctionNamed name) ||
      PExpr.hasFunctionNamed name cond || step.any (PFnStmt.hasFunctionNamed name) ||
      PFnStmt.hasFunctionNamed name body
  | .block body => body.any (PFnStmt.hasFunctionNamed name)
  | .ret value => value.map (PExpr.hasFunctionNamed name) |>.getD false
  | .unsupported .. => false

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
      else if PExpr.hasFunctionNamed f.name f.body ||
          (f.stmts.map (fun stmts => stmts.any (PFnStmt.hasFunctionNamed f.name))).getD false then
        .unsupported s!"SubroutineSymbol:recursive: function '{name}' calls itself"
      else
        match f.returnType.width env with
        | .error msg => .unsupported s!"SubroutineSymbol:return-type: {msg}"
        | .ok returnWidth => do
            let values ← E.evalFunctionArgs env elems st locals f.formals args
            match f.stmts with
            | some stmts =>
                let bindings := f.formals.zip values |>.map fun (formal, value) =>
                  (formal.name, value)
                let resultInit := if f.returnTwoState then
                  LVec.replicate returnWidth .l0 else LVec.xVec returnWidth
                let locals0 := SvState.set bindings f.name resultInit
                match ← E.execRuntimeFnStmts env elems st 65536 locals0 stmts with
                | .returned value => .ok (if f.isSigned then value.resizeSigned returnWidth else value.resizeU returnWidth)
                | .normal locals =>
                    match SvState.lookup locals f.name with
                    | some value => .ok (if f.isSigned then value.resizeSigned returnWidth else value.resizeU returnWidth)
                    | none => .unsupported s!"SubroutineSymbol:return: function '{name}' has no result variable"
            | none =>
                let bindings := f.formals.zip values |>.map fun (formal, value) => (formal.name, value)
                let value ← E.evalScalarLocals env elems st (some returnWidth) bindings f.body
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

mutual

def CoreMemDesign.evalIndexLocals (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) (e : PExpr) : Res LVec :=
  match evalInt env e with
  | .ok i => .ok (LVec.ofInt 32 i)
  | .error _ => E.evalExprLocals env elems st none locals e

def CoreMemDesign.evalAggPath (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) :
    List (Option String × Option PExpr) → Res AggPath
  | [] => .ok []
  | (some field, none) :: rest => do
      let tail ← E.evalAggPath env elems st locals rest
      .ok (.field field :: tail)
  | (none, some index) :: rest => do
      let iv ← E.evalIndexLocals env elems st locals index
      let some value := LVec.toInt? iv
        | .unsupported "MemberAccessExpression:aggregate: unknown index"
      let tail ← E.evalAggPath env elems st locals rest
      .ok (.index value :: tail)
  | _ :: _ => .unsupported "MemberAccessExpression:aggregate: malformed path"

def CoreMemDesign.evalAggregateMember (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (locals : SvState)
    (base : String) (path : List (Option String × Option PExpr)) : Res LVec := do
  let some decl := E.aggregateDecl? base
    | .unsupported s!"MemberAccessExpression:aggregate: declaration '{base}' is not present"
  let steps ← E.evalAggPath env elems st locals path
  let some value := st.aggregates.read? decl.id steps
    | .unsupported s!"MemberAccessExpression:aggregate: path in '{base}' is invalid"
  .ok value.bits

def CoreMemDesign.evalExprLocals (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (ctx : Option Nat) (locals : SvState) : PExpr → Res LVec
  | e@(.arrayElem name [index]) => do
      match E.memDecl? name with
      | some md =>
          let idx ← E.evalIndexLocals env elems st locals index
          match st.memory.readIndexId md.shape.id index.signedCast idx with
          | some v => .ok v
          | none => .unsupported s!"ArraySel: memory identity for '{name}' is not present"
      | none => E.evalScalarLocals env elems st ctx locals e
  | e@(.arrayElem name _) =>
      if E.memDecl? name |>.isSome then
        .unsupported s!"ArraySel:rank: memory '{name}' is not a one-rank element select"
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.arrayPart name _ _ _ _) =>
      match E.memDecl? name with
      | some _ =>
          .unsupported s!"ArraySel:part: memory '{name}' part select is outside this E slice"
      | none => E.evalScalarLocals env elems st ctx locals e
  | .aggregateMember base path => E.evalAggregateMember env elems st locals base path
  | e@(.bitSel base index) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then do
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
        match widthExpr with
        | .int width =>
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
            let operandType? := match operand.constSigned? env with
              | some signed =>
                  match declType? with
                  | some (w, _) => some (w, signed)
                  | none => some (32, signed)
              | none => match declType? with
                  | some t => some t
                  | none => (ctype env operand).toOption
            match operandType? with
            | some (operandWidth, signed) => do
                let value ← E.evalExprLocals env elems st (some operandWidth) locals operand
                .ok (if signed then value.resizeSigned width.toNat else value.resizeU width.toNat)
            | none => .unsupported "ConversionExpression:width"
        | _ => .unsupported "ConversionExpression:width"
      else E.evalFunction env elems st locals name [widthExpr, operand]
  | .functionCall name args => E.evalFunction env elems st locals name args
  | e@(.unary op a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then do
        evalMemUnary op (← E.evalExprLocals env elems st ctx locals a)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.binary op a b) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then do
        evalMemBin op (← E.evalExprLocals env elems st ctx locals a)
          (← E.evalExprLocals env elems st ctx locals b)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.ternary c a b) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then
        do
          let cv ← E.evalExprLocals env elems st none locals c
          let tv ← E.evalExprLocals env elems st ctx locals a
          let fv ← E.evalExprLocals env elems st ctx locals b
          .ok (LVec.ternary cv tv fv)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.concat xs) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then do
        let vs ← E.evalMemExprListLocals env elems st locals xs
        .ok (LVec.concatMany vs.toArray)
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.resize _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then do
        let v ← E.evalExprLocals env elems st ctx locals a
        .ok (v.resizeU (ctx.getD v.width))
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.signedResize _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then do
        let v ← E.evalExprLocals env elems st ctx locals a
        .ok (v.resizeSigned (ctx.getD v.width))
      else E.evalScalarLocals env elems st ctx locals e
  | e@(.squash2 _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e then do
        return (← E.evalExprLocals env elems st ctx locals a).toTwoState
      else E.evalScalarLocals env elems st ctx locals e
  | e => E.evalScalarLocals env elems st ctx locals e

def CoreMemDesign.evalMemExprListLocals (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (locals : SvState) : List PExpr → Res (List LVec)
  | [] => .ok []
  | e :: es => do
      let v ← E.evalExprLocals env elems st none locals e
      let vs ← E.evalMemExprListLocals env elems st locals es
      .ok (v :: vs)

end

def CoreMemDesign.evalIndex (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (e : PExpr) : Res LVec :=
  E.evalIndexLocals env elems st [] e

def CoreMemDesign.evalExpr (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (ctx : Option Nat) (e : PExpr) : Res LVec :=
  E.evalExprLocals env elems st ctx [] e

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
def CoreMemDesign.evalScalarAssignAtView (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (ctx : Option Nat) (index : Nat) (value : PExpr) : Res LVec :=
  if LeanModels.Sv.PExpr.hasFunctionCall value then
    -- User functions retain their parser node and need the source-shaped
    -- evaluator's formal binding and return conversion (§§13.4–13.5).
    E.evalFunctionExpr env elems st ctx (fun name args => E.evalFunction env elems st [] name args) value
  else if LeanModels.Sv.PExpr.hasTestPlusargs value then
    -- Calls, including `$test$plusargs`, depend on the explicit runtime
    -- environment carried by `CoreMemDesign`.  Keep the parser-shaped
    -- expression on the source evaluator instead of asking `Expr2` to
    -- manufacture a declared-signal value for an external query.
    E.evalRuntimeExpr env elems st ctx value
  else if LeanModels.Sv.PExpr.hasMemoryRead value ||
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
                  match st.memory.issueNba md.shape.id index.signedCast iv value with
                  | .missing => .unsupported s!"11.5.1: memory identity for '{name}' is not present"
                  | .noOp => .ok ([], [])
                  | .queued u => .ok ([], [u])
          | _ => .unsupported s!"11.5.1: memory NBA target '{name}' is not one-rank"
  | target => E.issueScalarTarget env elems st target value

def CoreMemDesign.writeMemoryAssign (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (target : PLhs)
    (md : CoreMemDecl) (value : LVec) : Res CoreMemState :=
  match target with
  | .arrayElem _ [(.int k)] =>
      match st.memory.lookupId md.shape.id with
      | some block =>
          let converted := md.shape.convert value
          if block.read k == converted then .ok st
          else
            match LeanModels.Sv.MemState.writeTarget env md.source target value st.memory with
            | .error msg => .unsupported msg
            | .ok none => .unsupported "10.3: continuous target is not one-rank"
            | .ok (some memory) => .ok { st with memory }
      | none => .unsupported s!"10.3: memory identity for '{md.source.name}' is not present"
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
  | .arrayElem _ [index] =>
      do
        let idx ← E.evalIndex env elems st index
        match st.memory.writeIndexId md.shape.id index.signedCast idx value with
        | some memory => .ok { st with memory }
        | none => .unsupported s!"11.5.1: memory identity for '{name}' is not present"
  | .arrayElem _ _ => .unsupported
      s!"11.5.1: memory initial target '{name}' is not one-rank"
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
          let v ← E.evalExpr env elems st (some width) value
          .ok (E.setScalarState st name v)
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name =>
          match E.scalarTarget name with
          | none => .unsupported s!"11.5.1: scalar initial target '{name}' is undeclared"
          | some width => do
              let v ← E.evalExpr env elems st (some width) value
              .ok (E.setScalarState st name v)
      | .arrayElem name [_] =>
          match E.memDecl? name with
          | none => .unsupported s!"11.5.1: memory initial target '{name}' is undeclared"
          | some md => do
              let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
              E.writeInitialCell env elems st target name md v
      | .arrayElem name _ =>
          .unsupported s!"11.5.1: memory initial target '{name}' is not one-rank"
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
      if isSimulationSeverityTask kind then .ok st
      else .unsupported s!"{kind}: {text}"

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
  | _ => E.readChanged before after reads

def CoreMemDesign.readChangedImplicitAt (E : CoreMemDesign)
    (before after : CoreMemState) (beforeView afterView : SvState)
    (index : Nat) (reads : List PExpr) : Res Bool :=
  match E.compiledImplicitReads[index]? with
  | some (some compiled) => CoreMemDesign.readChangedPure beforeView afterView compiled
  | _ => E.readChanged before after reads

mutual

def CoreMemDesign.execImplicitLoopValuesFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → List Int → PStmt → String → Res CoreMemState
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok st
  | fuel + 1, i :: rest, body, iterator => do
      let st' ← E.execImplicitStmtFuel (env.bindVal iterator i) elems st fuel body
      E.execImplicitLoopValuesFuel env elems st' fuel rest body iterator

def CoreMemDesign.execImplicitStmtFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → PStmt → Res CoreMemState
  | 0, _ => .timeout
  | fuel + 1, .localDecl _ _ _ => .ok st
  | fuel + 1, .automaticDecl .. =>
      .unsupported "E implicit body does not admit automatic procedural declarations"
  | fuel + 1, .blockingAssign name value =>
      match E.scalarTarget name with
      | none => .unsupported s!"9.2.2.2: scalar implicit target '{name}' is undeclared"
      | some width => do
          let v ← E.evalExpr env elems st (some width) value
          .ok (E.setScalarState st name v)
  | fuel + 1, .blockingAssignL target value =>
      match target with
      | .ident name =>
          match E.scalarTarget name with
          | none => .unsupported s!"9.2.2.2: scalar implicit target '{name}' is undeclared"
          | some width => do
              let v ← E.evalExpr env elems st (some width) value
              .ok (E.setScalarState st name v)
      | .arrayElem name [_] =>
          match E.memDecl? name with
          | none => .unsupported s!"9.2.2.2: memory implicit target '{name}' is undeclared"
          | some md => do
              let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
              E.writeInitialCell env elems st target name md v
      | .arrayElem name _ =>
          .unsupported s!"9.2.2.2: memory implicit target '{name}' is not one-rank"
      | .bitSel .. => do
          let st' ← E.execScalarTarget env elems st target value
          .ok st'
      | _ => .unsupported "9.2.2.2: packed or concatenated implicit target is outside this slice"
  | fuel + 1, .ifStmt cond yes no => do
      let cv ← E.evalExpr env elems st (some 1) cond
      if cv.condTrue then E.execImplicitStmtFuel env elems st fuel yes
      else match no with
        | none => .ok st
        | some stmt => E.execImplicitStmtFuel env elems st fuel stmt
  | fuel + 1, .block body => E.execImplicitStmtsFuel env elems st fuel body
  | fuel + 1, .forLoop iterator init condition step body =>
      match forValues2Route env iterator init condition step with
      | .timeout => .timeout
      | .unsupported e => .unsupported s!"ForLoopStatement: {e}"
      | .ok values => E.execImplicitLoopValuesFuel env elems st fuel values body iterator
  | fuel + 1, .caseStmt subject items default? mode check => do
      let sv ← E.evalExpr env elems st none subject
      match check with
      | .none =>
          let selected ← coreMemSelectCase E env elems st sv mode items default?
          match selected with
          | none => .ok st
          | some body => E.execImplicitStmtFuel env elems st fuel body
      | qualifier =>
          let n ← coreMemCaseHits E env elems st sv mode items
          if caseClaimOk qualifier default?.isSome n then
            let selected ← coreMemSelectCase E env elems st sv mode items default?
            match selected with
            | none => .ok st
            | some body => E.execImplicitStmtFuel env elems st fuel body
          else
            .unsupported s!"12.5.3: {caseCheckName qualifier}"
  | fuel + 1, .nbaAssign .. | fuel + 1, .nbaAssignL .. =>
      .unsupported "10.4.2: nonblocking assignment in implicit memory body"
  | fuel + 1, .unsupported kind text =>
      if isSimulationSeverityTask kind then .ok st
      else .unsupported s!"{kind}: {text}"

def CoreMemDesign.execImplicitStmtsFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) : Nat → List PStmt → Res CoreMemState
  | 0, _ => .timeout
  | fuel + 1, [] => .ok st
  | fuel + 1, stmt :: rest => do
      let st' ← E.execImplicitStmtFuel env elems st fuel stmt
      E.execImplicitStmtsFuel env elems st' fuel rest

end

def CoreMemDesign.execImplicitStmt (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (stmt : PStmt) : Res CoreMemState :=
  E.execImplicitStmtFuel env elems st 4096 stmt

def CoreMemDesign.execImplicitStmts (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (stmts : List PStmt) : Res CoreMemState :=
  E.execImplicitStmtsFuel env elems st 4096 stmts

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

def CoreMemDesign.execCombLoopValuesFuel (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view locals : SvState) :
    Nat → List Int → PStmt → String → Res (CoreMemState × SvState × SvState)
  | 0, _, _, _ => .timeout
  | fuel + 1, [], _, _ => .ok (st, view, locals)
  | fuel + 1, i :: rest, body, iterator => do
      let (st', view', locals') ←
        E.execCombStmtFuel (env.bindVal iterator i) elems st view locals fuel body
      E.execCombLoopValuesFuel env elems st' view' locals' fuel rest body iterator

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
      | .arrayElem name [_] =>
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
      | .arrayElem name _ =>
          .unsupported s!"9.2.2.2: memory always_comb target '{name}' is not one-rank"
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
      if isSimulationSeverityTask kind then .ok (st, view, locals)
      else .unsupported s!"{kind}: {text}"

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
    CoreMemDesign.execCombStmtsFuel, htargetN, htargetM, htestN, htestM,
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

def CoreMemDesign.runCombAt (E : CoreMemDesign) (before : CoreMemState)
    (beforeView : SvState) (current : CoreMemState) (currentView : SvState)
    (index : Nat) : List CoreMemProc → Res CoreMemState
  | [] => .ok current
  | .primitive _ _ _ :: rest => E.runCombAt before beforeView current currentView (index + 1) rest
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
        E.runCombAt before beforeView current currentView (index + 1) rest
      else
        let (after, afterView) ←
          E.execCombStmtAtView E.env E.elems current currentView body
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

def CoreMemDesign.runCombPass (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runCombAt before (E.scalar.view before.scalar) current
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

def CoreMemDesign.runComb (E : CoreMemDesign) (before current : CoreMemState) :
    List CoreMemProc → Res CoreMemState := fun procs =>
  E.runCombQuiesce 4096 before current procs

/- A blocking edge write updates the retained state immediately.  The same
one-rank source-shaped memory target used by the initializer and combinational
routes is accepted here; NBA targets continue through `issueTarget` below. -/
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
          match indices with
          | [_] => do
              let v ← E.evalExpr env elems st (some md.shape.elemWidth) value
              E.writeInitialCell env elems st target name md v
          | _ => .unsupported s!"9.2.2.1: memory edge target '{name}' is not one-rank"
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
              match indices with
              | [_] => do
                  let v ← E.evalExprLocals env elems st (some md.shape.elemWidth) locals value
                  CoreMemExec.withLocals locals (CoreMemExec.fromQueue st (E.issueTarget env elems st target v))
              | _ => .unsupported s!"11.5.1: memory target '{name}' is not one-rank"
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
          else
            .unsupported s!"12.5.3: {caseCheckName qualifier}"
  | fuel + 1, .unsupported kind text =>
      if isSimulationSeverityTask kind then
        .ok { state := st, scalarQ := [], memoryQ := [], locals }
      else
        .unsupported s!"{kind}: {text}"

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
  | fuel + 1, stmt => E.execStmtFuel env elems st locals (fuel + 1) stmt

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
  else E.execStmtFuel env elems st [] 4096 stmt

def CoreMemDesign.execStmts (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (stmts : List PStmt) : CoreMemExec :=
  E.execStmtsFuel env elems st [] 4096 stmts

def CoreMemDesign.execLoopValues (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (values : List Int) (body : PStmt) (iterator : String) : CoreMemExec :=
  E.execLoopValuesFuel env elems st [] 4096 values body iterator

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

/-! W7 containment.  The primitive evaluator historically mapped every
unknown two-input primitive to an all-x value.  Until the clause-28 truth
tables are implemented, admit only the operations whose existing evaluator
is exact and refuse the rest loudly. -/
def CoreMemPrimitive.checkOp (op : String) : Res Unit :=
  match op with
  | "and" | "or" | "xor" | "xnor" => .ok ()
  | _ => .unsupported s!"28: primitive '{op}' truth table is not admitted"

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
      match target, inputs with
      | .ident name, [left, right] => do
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"28: primitive target '{name}' is undeclared"
          let a ← E.evalExprLocals env elems st none view left
          let b ← E.evalExprLocals env elems st none view right
          let value := match op with
            | "and" => evalBinOp .land a b
            | "or" => evalBinOp .lor a b
            | "xor" => evalBinOp .xor a b
            | "xnor" => evalUnaryOp .bnot (evalBinOp .xor a b)
            | _ => LVec.xVec width
          let st' := E.setScalarState st name (value.resizeU width)
          E.settleAssignAtBeforeArrayBitSel env elems st' (E.scalar.view st'.scalar) (index + 1) rest
      | _, _ => .unsupported s!"28: unsupported primitive '{op}' arity or target"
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



def CoreMemDesign.settleAssignAt (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (view : SvState) (index : Nat) : List CoreMemProc →
    Res (CoreMemState × SvState)
  | [] => .ok (st, view)
  | .primitive op target inputs :: rest =>
      match target, inputs with
      | .ident name, [left, right] => do
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"28: primitive target '{name}' is undeclared"
          let a ← E.evalExprLocals env elems st none view left
          let b ← E.evalExprLocals env elems st none view right
          let value := match op with
            | "and" => evalBinOp .land a b
            | "or" => evalBinOp .lor a b
            | "xor" => evalBinOp .xor a b
            | "xnor" => evalUnaryOp .bnot (evalBinOp .xor a b)
            | _ => LVec.xVec width
          let st' := E.setScalarState st name (value.resizeU width)
          E.settleAssignAt env elems st' (E.scalar.view st'.scalar) (index + 1) rest
      | _, _ => .unsupported s!"28: unsupported primitive '{op}' arity or target"
  | .assign target value :: rest => do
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
            E.settleAssignAt env elems st' view' (index + 1) rest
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
                    E.settleAssignAt env elems st' view' (index + 1) rest
                | none => .unsupported s!"10.3: scalar target '{name}' is undeclared"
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
      match target, inputs with
      | .ident name, [left, right] => do
          let width ← match E.scalarWidth? name with
            | some w => .ok w
            | none => .unsupported s!"28: primitive target '{name}' is undeclared"
          let a ← E.evalExprLocals env elems st none view left
          let b ← E.evalExprLocals env elems st none view right
          let value := match op with
            | "and" => evalBinOp .land a b
            | "or" => evalBinOp .lor a b
            | "xor" => evalBinOp .xor a b
            | "xnor" => evalUnaryOp .bnot (evalBinOp .xor a b)
            | _ => LVec.xVec width
          let st' := E.setScalarState st name (value.resizeU width)
          E.settleAssignAtV0 env elems st' (E.scalar.view st'.scalar) (index + 1) rest
      | _, _ => .unsupported s!"28: unsupported primitive '{op}' arity or target"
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
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | assign target value =>
          cases target with
          | ident name =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | bitSel name select =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | partSel name msb lsb =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | concat parts =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | arrayElem name indices =>
              cases indices with
              | nil =>
                  simp_all [CoreMemProc.noArrayBitSelTargets,
                    CoreMemProc.noArrayBitSelTarget,
                    CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | cons first tail =>
                  cases tail with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons second more =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | arrayBitSel name indices bit =>
              simp_all [CoreMemProc.noArrayBitSelTargets,
                CoreMemProc.noArrayBitSelTarget,
                CoreMemDesign.settleAssignAtV0,
                CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | arrayPart name indices mode a b =>
              cases mode with
              | range =>
                  cases indices with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons first tail =>
                      cases tail with
                      | nil =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                      | cons second more =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | up =>
                  cases indices with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons first tail =>
                      cases tail with
                      | nil =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                      | cons second more =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | down =>
                  cases indices with
                  | nil =>
                      simp_all [CoreMemProc.noArrayBitSelTargets,
                        CoreMemProc.noArrayBitSelTarget,
                        CoreMemDesign.settleAssignAtV0,
                        CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                  | cons first tail =>
                      cases tail with
                      | nil =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
                      | cons second more =>
                          simp_all [CoreMemProc.noArrayBitSelTargets,
                            CoreMemProc.noArrayBitSelTarget,
                            CoreMemDesign.settleAssignAtV0,
                            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
          | aggregateMember base path =>
              cases path with
              | nil =>
                  simp_all [CoreMemProc.noArrayBitSelTargets,
                    CoreMemProc.noArrayBitSelTarget,
                    CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.settleAssignAtBeforeArrayBitSel]
              | cons first tail =>
                  simp_all [CoreMemProc.noArrayBitSelTargets,
                    CoreMemProc.noArrayBitSelTarget,
                    CoreMemDesign.settleAssignAtV0,
                    CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | primitive op target inputs =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | initial body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | comb body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | implicit body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | event events body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | latch body =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
            CoreMemDesign.settleAssignAtBeforeArrayBitSel]
      | unsupported kind text =>
          simp_all [CoreMemProc.noArrayBitSelTargets,
            CoreMemProc.noArrayBitSelTarget,
            CoreMemDesign.settleAssignAtV0,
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
  | .assign (.arrayElem name [ix]) value => E.memDecl? name = none → ∀ st,
      E.execScalarTarget env elems st (.arrayElem name [ix]) value =
        E.writeScalarBitAssign env elems st name ix value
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
              | [], _ => simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, ih]
              | [ix], hp =>
                  have hp' : E.memDecl? name = none → ∀ st,
                      E.execScalarTarget env elems st (.arrayElem name [ix]) value =
                        E.writeScalarBitAssign env elems st name ix value := hp
                  cases hm : E.memDecl? name with
                  | none =>
                      simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, hm,
                        hp' hm, ih]
                  | some md =>
                      simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0, hm, ih]
              | _ :: _ :: _, _ =>
                  simp [CoreMemDesign.settleAssignAt, CoreMemDesign.settleAssignAtV0]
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
              cases mode <;> cases indices <;>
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
  | .assign (.arrayElem name [_]) _ => E.memDecl? name ≠ none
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
          | [_], hm => intro hn; exact absurd hn hm
          | _ :: _ :: _, _ => trivial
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

def CoreMemDesign.settleCanonical (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat))
    (st : CoreMemState) (procs : List CoreMemProc) : Res CoreMemState :=
  E.settleAssignQuiesce 4096 env elems st procs

/-! Continuous assignments and procedural combinational blocks share the
active region.  A combinational block can therefore change a continuous
assignment's source, which in turn must wake a later combinational block in
the same slot.  The ordinary `runComb` fixed point only observes procedural
updates, so this wrapper alternates its retained comb pass with the
source-shaped continuous-assignment settle until both regions are quiet
(IEEE 1800-2023 §4.5). -/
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

def CoreMemDesign.settleAssignWithView (E : CoreMemDesign) (env : IEnv)
    (elems : List (String × Nat)) (st : CoreMemState) (view : SvState)
    (procs : List CoreMemProc) :
    Res (CoreMemState × SvState) :=
  do
    let _ ← CoreMemPrimitive.checkList procs
    let st0 := E.resetResolvedNets st
    let view0 := E.scalar.view st0.scalar
    let (st', view') ← E.settleAssignAt env elems st0 view0 0 procs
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
      if kind.startsWith "SysCall:" then some s!"{kind}: {text}" else none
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

def CoreMemDesign.execDeclInitializers (E : CoreMemDesign) (st : CoreMemState) :
    List (String × PExpr × Nat) → Res CoreMemState
  | [] => .ok st
  | (name, expr, width) :: rest => do
      let value ← E.evalExpr E.env E.elems st (some width) expr
      let st' := E.setScalarState st name value
      E.execDeclInitializers st' rest

def CoreMemDesign.initialState (E : CoreMemDesign) : Res CoreMemState := do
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
  if !E.hasComb then
    .ok settled
  else
    let (settled, settledView) ←
      E.settleAssignWithView E.env E.elems settled (E.scalar.view settled.scalar) E.processes.toList
    let combed ← E.runCombInitialQuiesce 4096 settled E.processes.toList
    let combedView := E.scalar.view combed.scalar
    let (final, _) ← E.settleAssignWithView E.env E.elems combed combedView E.processes.toList
    .ok final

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
            let a ← E.execStmtFuel env elems acc.state [] 4096 q.body
            let next := CoreMemExec.append acc a
            E.runEdgesActiveScan env elems before after (index + 1)
              (index :: ran) next rest
        | .event events body => do
            let a ← E.execStmtFuel env elems acc.state [] 4096 body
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
      E.runImplicit st settled E.processes.toList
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
      E.runImplicit st settled E.processes.toList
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
      E.runImplicit st settled E.processes.toList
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
      E.runImplicit st pre E.processes.toList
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
  let settled ← E.settleCanonical E.env E.elems { committed with memory } E.processes.toList
  let activated ← if E.hasImplicit then E.runImplicit st settled E.processes.toList else .ok settled
  let combed ← if E.hasComb then E.runCombSettleQuiesce 4096 combBefore activated E.processes.toList
    else E.settleCanonical E.env E.elems activated E.processes.toList
  .ok combed

def CoreMemDesign.stepRoute (E : CoreMemDesign) (st : CoreMemState) (entry : SvState) : Res CoreMemState := do
  let (pre, before, after) ← E.prepareStep st entry
  match 4096 with
  | 0 => .unsupported "4.5: event slot did not quiesce within the canonical E bound"
  | n + 1 =>
      let next ← E.edgePassRoute pre before after pre
      let nextView := E.scalar.view next.scalar
      let caused := E.processes.toList.any (CoreMemProc.firesIn after nextView)
      if caused then .unsupported "4.5: event slot did not quiesce within the canonical E bound"
      else .ok next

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

#guard coreMemCombSelfReadViol
    [.alwaysComb (.block [
      .blockingAssign "y" (.ident "t"),
      .blockingAssign "t" (.ident "a")])] == some "t"
#guard coreMemCombSelfReadViol
    [.alwaysComb (.blockingAssign "y" (.ident "a"))] == none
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

end LeanModels.Sv.Kernel

#print axioms LeanModels.Sv.Kernel.CoreMemDesign.step
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.execScalarTarget_bitSel_eq_old
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.execScalarTarget_arrayElem_eq_old
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.settleAssignAt_eq_V0
#print axioms LeanModels.Sv.Kernel.CoreMemDesign.settleAssignAt_eq_beforeArrayBitSel
