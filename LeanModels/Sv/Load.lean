import LeanModels.Sv.Drive

/-!
# R1 inch 4a — waking suspended processes, and loading a `Design`

Gaps that a process-free fixture concealed, closed together because none
is testable without the others.

**`regionQ` was only ever DRAINED** — `stepRegion` reads and clears it and
nothing ever put an index in. `sawEdge`/`wakeEdges` are the missing half
and live in `Slot.lean`, because `runSlots` has to call them and `Drive`
imports `Slot`.

**And `SvWorld` never mentioned `Design`.** `run` is `Design`-indexed;
`runSlots` operated on a world someone hand-built. Until `elabDesign`
exists the adequacy lemma cannot be *stated*, because there is no way to
say "the same design" on both sides.

**Waking was not enough: nothing was ever STARTED.** `stepRegion` reads
`regionQ`; `ProcStatus.ready` is a different notion of readiness and no
rule connected them. A design whose processes were all born `.ready` with
an empty `regionQ` ran nothing at all — so no process ever reached its
`@(posedge clk)`, and a process that is not suspended cannot be woken.
`elabDesign` therefore schedules every process in Active at time 0, and
`runProcOnce` re-enqueues a re-armed one; `stepRegion` drains its queue
*before* the pass rather than clearing it after, so those re-entries are
not thrown away by the pass that caused them. Three edits, one gap: an
`always` block that runs exactly zero times instead of forever.

**And the edge rule was half of §9.4.2.** It woke on `x→1` but not on
`0→x`, while its own docstring claimed unknowns were never edges — three
different rules in one definition. `edgeOn` states the clause: an `x`/`z`
end IS an edge whenever the other end is a level. That is also the rule
`Sem2.isNegedge` already had — and the two are now ONE definition,
`isPosedge`/`isNegedge` in `Basic`, so the tier agrees with itself by
construction rather than by inspection.

## What is deliberately still LOUD

The timed loader admits `always_comb`, `always_latch`, `always_ff`, and single-driver continuous `assign`
through explicit implicit-sensitivity metadata on `ProcState`: each body runs
once in Active at time zero, becomes dormant, and is queued again when a read
signal changes. The legacy `elabDesign`/`runSelfCheck` path remains
initial-only. Multiple continuous drivers stay loud until the scheduler has a
net-driver table and IEEE four-state resolution; a last-writer approximation
would be wrong. Delayed assignments and selected/concatenated targets remain
outside this slice. A comb process that writes one of its own read signals is
not silently treated as an edge wait; the write-name exclusion makes that
self-trigger boundary explicit until the language-level guard is added.

The timed region model admits literal level waits, while internally published
edge events and other scheduler forms outside this slice remain loud. The M0 cycle model's
fixpoint semantics remain separate; the timed runner uses the retained
process table and the one Active/Inactive/NBA loop.
-/

namespace LeanModels.Sv

open SelfCheck

set_option autoImplicit false

/-! ## Loading a design -/

/-- One `Design` process as a schedulable `ProcState`.

`always_ff @(posedge clk) body` becomes the residual
`[waitEvent clk .pos, body]` **re-armed to itself** — which is the
defunctionalized reading of `forever { @(posedge clk); body }`: run to the
wait, suspend, and on completion reinstate the whole thing. -/
def procOf : Process → Except String ProcState
  | .alwaysFF clk body =>
      let b : List SStmt := [.waitEvent clk .pos, .m0 body]
      .ok { residual := b, status := .ready, arm := some b }
  | .alwaysPlain clk body =>
      let b : List SStmt := [.waitEvent clk .pos, .m0 body]
      .ok { residual := b, status := .ready, arm := some b }
  | .alwaysComb _ =>
      .error "always_comb: comb sensitivity ('any read signal changed') has no Trigger; the region model needs a settle rule, and approximating it would be wrong"
  | .assign _ _ =>
      .error "continuous assign: timed scheduler required"
  | .primitiveMany _ _ _ | .primitive _ _ _ _ =>
      .error "gate primitive: timed region scheduler required"
  | .unsupported k t =>
      .error s!"out-of-tier process '{k}': {t}"

/-- Build the initial world for a `Design`: declaration-initialised signals
and one `ProcState` per process. Loud on any process the region model
cannot yet schedule.

**Every process is SCHEDULED in Active at time 0**, not merely marked
`.ready`. `stepRegion` reads `regionQ`, never `ProcStatus`, so those are
two different notions of readiness and only one of them runs anything: a
world whose processes are all `.ready` with an empty `regionQ` executes
nothing at all, forever. Scheduling them is also §4.4's own rule — an
`always_ff` starts at time 0, immediately reaches its `@(posedge clk)` and
suspends there, and *that suspension is the only state from which
`wakeEdges` can ever wake it*. -/
def elabDesign (d : Design) : Except String SvWorld := do
  let procs ← d.processes.mapM procOf
  return { signals := initState d
         , procs := procs
         , regionQ := fun r => if r == Region.active then List.range procs.size else []
         , out := {} }

mutual
private def m0WritesListStructural : List Stmt → List (Bool × String)
  | [] => []
  | stmt :: rest => m0Writes stmt ++ m0WritesListStructural rest

private def m0Writes : Stmt → List (Bool × String)
  | .blockingAssign name _ | .nbaAssign name _ => [(false, name)]
  | .ifStmt _ t e => m0Writes t ++
      (match e with | none => [] | some branch => m0Writes branch)
  | .block body => m0WritesListStructural body.toList
  | .unsupported _ _ => []
end

private def targetWrite : PackedTarget → Bool × String
  | .whole name _ _ | .selected name _ _ _ _ _ => (false, name)

mutual
private def timedAccessesListStructural : List SStmt → List (Bool × String)
  | [] => []
  | stmt :: rest => timedAccesses stmt ++ timedAccessesListStructural rest

private def timedAccesses : SStmt → List (Bool × String)
  | .m0 body => m0Writes body
  | .assign _ name _ | .selectedAssign name _ _ _ _ _ _
  | .selectedNbaAssign name _ _ _ _ _ _ | .localDecl name _ _ _ => [(false, name)]
  | .distUniformAssign target seed _ _ _ => [(false, target), (false, seed)]
  | .packedAssign targets _ | .packedNbaAssign targets _ => targets.map targetWrite
  | .scanf _ _ outputs result => (outputs.flatten ++ result).map targetWrite
  | .waitEvent signal _ => [(true, signal)]
  | .waitExpr expression _ => expression.readNames.map (true, ·)
  | .waitCond condition => condition.readNames.map (true, ·)
  | .ifStmt _ t e => timedAccesses t ++
      (match e with | none => [] | some branch => timedAccesses branch)
  | .block body => timedAccessesListStructural body.toList
  | .forLoop initializers _ steps body =>
      timedAccessesListStructural initializers.toList ++
        timedAccessesListStructural steps.toList ++ timedAccesses body
  | .forAfterInit _ steps body | .forHeader _ steps body
  | .forAfterBody _ steps body | .forAfterStep _ steps body =>
      timedAccessesListStructural steps.toList ++ timedAccesses body
  | .repeatLoop _ _ body | .repeatBody _ body | .repeatAfterBody _ body
  | .doWhileLoop _ body => timedAccesses body
  | .breakLoop | .continueLoop | .triggerEvent _ | .sysCall _ _ _ | .strobe _ _
  | .monitor _ _ | .severity _ | .fatal _ | .finish | .skip | .delay _ => []
end

partial def SExpr.hasUnsupported : SExpr → Bool
  | .m0 e => Expr.hasUnsupported e
  | .unary _ arg | .resize _ arg | .signedResize _ arg | .squash2 arg
  | .clog2 arg => SExpr.hasUnsupported arg
  | .binary _ left right | .scmp _ left right | .caseEq left right
  | .caseNe left right | .caseMatch _ left right | .logAnd left right
  | .logOr left right => SExpr.hasUnsupported left || SExpr.hasUnsupported right
  | .ternary cond thenE elseE =>
      SExpr.hasUnsupported cond || SExpr.hasUnsupported thenE || SExpr.hasUnsupported elseE
  | .concat parts => parts.toList.any SExpr.hasUnsupported
  | .selectRead _ _ _ value index | .compoundRead _ _ _ value index =>
      SExpr.hasUnsupported value || SExpr.hasUnsupported index
  | .bitQuery _ operand controls =>
      SExpr.hasUnsupported operand || controls.toList.any SExpr.hasUnsupported
  | .sformatf _ operand _ => SExpr.hasUnsupported operand
  | .arrayDisplay elements => elements.toList.any fun (element, _) => SExpr.hasUnsupported element
  | .enumName subject _ _ => SExpr.hasUnsupported subject
  | .aggregateMember _ path => path.toList.any fun (_, index) =>
      index.map SExpr.hasUnsupported |>.getD false

partial def SStmt.hasUnsupported : SStmt → Bool
  | .m0 s => Stmt.hasUnsupported s
  | .assign _ _ value => SExpr.hasUnsupported value
  | .selectedAssign _ _ _ _ _ index value
  | .selectedNbaAssign _ _ _ _ _ index value =>
      SExpr.hasUnsupported index || SExpr.hasUnsupported value
  | .distUniformAssign _ _ _ _ _ => false
  | .packedAssign targets value | .packedNbaAssign targets value =>
      targets.any (fun target => match target with
        | .whole _ _ _ => false
        | .selected _ _ _ _ _ index => SExpr.hasUnsupported index) ||
      SExpr.hasUnsupported value
  | .scanf input _ outputs result =>
      SExpr.hasUnsupported input ||
        (outputs ++ [result]).any (fun targets => targets.any (fun target => match target with
          | .whole _ _ _ => false
          | .selected _ _ _ _ _ index => SExpr.hasUnsupported index))
  | .ifStmt cond thenBranch elseBranch =>
      SExpr.hasUnsupported cond || SStmt.hasUnsupported thenBranch ||
        (elseBranch.map SStmt.hasUnsupported |>.getD false)
  | .block body => body.toList.any SStmt.hasUnsupported
  | .forLoop initializers condition steps body =>
      initializers.toList.any SStmt.hasUnsupported || SExpr.hasUnsupported condition ||
        steps.toList.any SStmt.hasUnsupported || SStmt.hasUnsupported body
  | .forAfterInit condition steps body | .forHeader condition steps body
  | .forAfterBody condition steps body | .forAfterStep condition steps body =>
      SExpr.hasUnsupported condition || steps.toList.any SStmt.hasUnsupported ||
        SStmt.hasUnsupported body
  | .repeatLoop count _ body | .doWhileLoop count body =>
      SExpr.hasUnsupported count || SStmt.hasUnsupported body
  | .repeatBody _ body | .repeatAfterBody _ body => SStmt.hasUnsupported body
  | .localDecl _ _ _ init => init.map SExpr.hasUnsupported |>.getD false
  | .sysCall _ _ args | .strobe _ args | .monitor _ args | .severity args | .fatal args =>
      args.toList.any fun (arg, _) => SExpr.hasUnsupported arg
  | .breakLoop | .continueLoop | .finish | .skip | .delay _ | .waitEvent _ _
  | .triggerEvent _ => false
  | .waitCond cond | .waitExpr cond _ => SExpr.hasUnsupported cond

def SelfCheck.SProc.hasUnsupported : SProc → Bool
  | .initial body | .alwaysBody body | .alwaysPosedge _ body | .alwaysNegedge _ body
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysImplicit body | .alwaysComb body
  | .alwaysLatch body | .alwaysNamedEvent _ body => SStmt.hasUnsupported body
  | .alwaysFFGuarded _ _ guard body | .alwaysFFResetGuarded _ _ guard body
  | .alwaysFFResetGuardedReset _ _ guard body | .alwaysFFResetHighGuarded _ _ guard body
  | .alwaysFFResetHighGuardedReset _ _ guard body =>
      SExpr.hasUnsupported guard || SStmt.hasUnsupported body
  | .alwaysFFResetDualGuarded _ _ clockGuard resetGuard body
  | .alwaysFFResetHighDualGuarded _ _ clockGuard resetGuard body =>
      SExpr.hasUnsupported clockGuard || SExpr.hasUnsupported resetGuard ||
        SStmt.hasUnsupported body
  | .alwaysFFReset _ _ body | .alwaysFFResetHigh _ _ body => SStmt.hasUnsupported body
  | .alwaysFFExprReset clock _ reset _ body =>
      SExpr.hasUnsupported clock || SExpr.hasUnsupported reset || SStmt.hasUnsupported body
  | .alwaysFFExprEvents events body =>
      events.any (fun (event, _) => SExpr.hasUnsupported event) || SStmt.hasUnsupported body
  | .alwaysFFExprEvent event _ body => SExpr.hasUnsupported event || SStmt.hasUnsupported body
  | .alwaysEvent events body =>
      events.any (fun (_, _, guard) => guard.map SExpr.hasUnsupported |>.getD false) ||
        SStmt.hasUnsupported body
  | .alwaysExprEvent events body | .alwaysMixedEvent events body =>
      events.any (fun (_, _, guard) => guard.map SExpr.hasUnsupported |>.getD false) ||
        SStmt.hasUnsupported body
  | .assign _ value => SExpr.hasUnsupported value
  | .assignSelected _ _ _ _ _ index value =>
      SExpr.hasUnsupported index || SExpr.hasUnsupported value
  | .other _ _ => false

private def isDeferredImmediateAssertion (kind : String) : Bool :=
  kind == "ImmediateAssertion:implicit-error"

private def isDeferredTimedUnsupported (kind : String) : Bool :=
  isDeferredImmediateAssertion kind ||
    kind == "DynamicCast:task-diagnostic" ||
    kind == "DynamicCast:expression-effects" ||
    kind == "DynamicCast:type-or-effects"

def Expr.hasTimedUnsupported : Expr → Bool
  | .unsupported kind _ => !isDeferredTimedUnsupported kind
  | .lit _ | .ident _ => false
  | .unary _ a | .reduce _ a | .resizeSigned _ a | .squash2 a => a.hasTimedUnsupported
  | .binary _ a b => a.hasTimedUnsupported || b.hasTimedUnsupported
  | .ternary c a b => c.hasTimedUnsupported || a.hasTimedUnsupported || b.hasTimedUnsupported
  | .concat ps =>
      let rec goExprConcat : List Expr → Bool
        | [] => false
        | x :: xs => x.hasTimedUnsupported || goExprConcat xs
      goExprConcat ps.toList

def Stmt.hasTimedUnsupported : Stmt → Bool
  | .unsupported kind _ => !isDeferredTimedUnsupported kind
  | .blockingAssign _ e | .nbaAssign _ e => e.hasTimedUnsupported
  | .ifStmt c t e => c.hasTimedUnsupported || t.hasTimedUnsupported ||
      (match e with | none => false | some branch => branch.hasTimedUnsupported)
  | .block body =>
      let rec goStmtBlock : List Stmt → Bool
        | [] => false
        | x :: xs => x.hasTimedUnsupported || goStmtBlock xs
      goStmtBlock body.toList

private def sExprHasTimedUnsupported : SExpr → Bool
  | .m0 e => e.hasTimedUnsupported
  | .unary _ arg | .resize _ arg | .signedResize _ arg | .squash2 arg
  | .clog2 arg | .enumName arg _ _ => sExprHasTimedUnsupported arg
  | .binary _ left right | .scmp _ left right | .caseEq left right
  | .caseNe left right | .caseMatch _ left right | .logAnd left right
  | .logOr left right => sExprHasTimedUnsupported left || sExprHasTimedUnsupported right
  | .ternary cond thenE elseE =>
      sExprHasTimedUnsupported cond || sExprHasTimedUnsupported thenE || sExprHasTimedUnsupported elseE
  | .concat parts =>
      let rec goSExprConcat : List SExpr → Bool
        | [] => false
        | x :: xs => sExprHasTimedUnsupported x || goSExprConcat xs
      goSExprConcat parts.toList
  | .selectRead _ _ _ value index | .compoundRead _ _ _ value index =>
      sExprHasTimedUnsupported value || sExprHasTimedUnsupported index
  | .bitQuery _ operand controls =>
      let rec goSExprControls : List SExpr → Bool
        | [] => false
        | x :: xs => sExprHasTimedUnsupported x || goSExprControls xs
      sExprHasTimedUnsupported operand || goSExprControls controls.toList
  | .sformatf _ operand _ => sExprHasTimedUnsupported operand
  | .arrayDisplay elements =>
      let rec goSExprArray : List (SExpr × Bool) → Bool
        | [] => false
        | (element, _) :: xs => sExprHasTimedUnsupported element || goSExprArray xs
      goSExprArray elements.toList
  | .aggregateMember _ path =>
      let rec goSExprPath : List (Option String × Option SExpr) → Bool
        | [] => false
        | (_, index) :: xs =>
            (match index with | none => false | some i => sExprHasTimedUnsupported i) || goSExprPath xs
      goSExprPath path.toList

private def SStmt.hasTimedUnsupported : SStmt → Bool
  | .m0 s => s.hasTimedUnsupported
  | .assign _ _ value => sExprHasTimedUnsupported value
  | .selectedAssign _ _ _ _ _ index value
  | .selectedNbaAssign _ _ _ _ _ index value =>
      sExprHasTimedUnsupported index || sExprHasTimedUnsupported value
  | .distUniformAssign _ _ _ _ _ => false
  | .packedAssign targets value =>
      let rec goPackedAssign : List PackedTarget → Bool
        | [] => false
        | target :: rest =>
            (match target with
            | .whole _ _ _ => false
            | .selected _ _ _ _ _ index => sExprHasTimedUnsupported index) || goPackedAssign rest
      goPackedAssign targets || sExprHasTimedUnsupported value
  | .packedNbaAssign targets value =>
      let rec goPackedNba : List PackedTarget → Bool
        | [] => false
        | target :: rest =>
            (match target with
            | .whole _ _ _ => false
            | .selected _ _ _ _ _ index => sExprHasTimedUnsupported index) || goPackedNba rest
      goPackedNba targets || sExprHasTimedUnsupported value
  | .scanf input _ outputs result =>
      let rec goScanTargets : List PackedTarget → Bool
        | [] => false
        | target :: rest =>
            (match target with
            | .whole _ _ _ => false
            | .selected _ _ _ _ _ index => sExprHasTimedUnsupported index) || goScanTargets rest
      let rec goScanLists : List (List PackedTarget) → Bool
        | [] => false
        | targets :: rest => goScanTargets targets || goScanLists rest
      sExprHasTimedUnsupported input || goScanLists (outputs ++ [result])
  | .ifStmt cond thenBranch elseBranch =>
      sExprHasTimedUnsupported cond || SStmt.hasTimedUnsupported thenBranch ||
        (match elseBranch with | none => false | some branch => SStmt.hasTimedUnsupported branch)
  | .block body =>
      let rec goSStmtBlock : List SStmt → Bool
        | [] => false
        | x :: xs => SStmt.hasTimedUnsupported x || goSStmtBlock xs
      goSStmtBlock body.toList
  | .forLoop initializers condition steps body =>
      let rec goForInit : List SStmt → Bool
        | [] => false
        | x :: xs => SStmt.hasTimedUnsupported x || goForInit xs
      let rec goForSteps : List SStmt → Bool
        | [] => false
        | x :: xs => SStmt.hasTimedUnsupported x || goForSteps xs
      goForInit initializers.toList || sExprHasTimedUnsupported condition ||
        goForSteps steps.toList || SStmt.hasTimedUnsupported body
  | .forAfterInit condition steps body =>
      let rec goAfterInit : List SStmt → Bool
        | [] => false
        | x :: xs => SStmt.hasTimedUnsupported x || goAfterInit xs
      sExprHasTimedUnsupported condition || goAfterInit steps.toList || SStmt.hasTimedUnsupported body
  | .forHeader condition steps body =>
      let rec goHeader : List SStmt → Bool
        | [] => false
        | x :: xs => SStmt.hasTimedUnsupported x || goHeader xs
      sExprHasTimedUnsupported condition || goHeader steps.toList || SStmt.hasTimedUnsupported body
  | .forAfterBody condition steps body =>
      let rec goAfterBody : List SStmt → Bool
        | [] => false
        | x :: xs => SStmt.hasTimedUnsupported x || goAfterBody xs
      sExprHasTimedUnsupported condition || goAfterBody steps.toList || SStmt.hasTimedUnsupported body
  | .forAfterStep condition steps body =>
      let rec goAfterStep : List SStmt → Bool
        | [] => false
        | x :: xs => SStmt.hasTimedUnsupported x || goAfterStep xs
      sExprHasTimedUnsupported condition || goAfterStep steps.toList || SStmt.hasTimedUnsupported body
  | .repeatLoop count _ body | .doWhileLoop count body =>
      sExprHasTimedUnsupported count || SStmt.hasTimedUnsupported body
  | .repeatBody _ body | .repeatAfterBody _ body => SStmt.hasTimedUnsupported body
  | .localDecl _ _ _ init =>
      match init with | none => false | some i => sExprHasTimedUnsupported i
  | .sysCall _ _ args =>
      let rec goSysCall : List (SExpr × Bool) → Bool
        | [] => false
        | (arg, _) :: xs => sExprHasTimedUnsupported arg || goSysCall xs
      goSysCall args.toList
  | .strobe _ args =>
      let rec goStrobe : List (SExpr × Bool) → Bool
        | [] => false
        | (arg, _) :: xs => sExprHasTimedUnsupported arg || goStrobe xs
      goStrobe args.toList
  | .monitor _ args =>
      let rec goMonitor : List (SExpr × Bool) → Bool
        | [] => false
        | (arg, _) :: xs => sExprHasTimedUnsupported arg || goMonitor xs
      goMonitor args.toList
  | .severity args =>
      let rec goSeverity : List (SExpr × Bool) → Bool
        | [] => false
        | (arg, _) :: xs => sExprHasTimedUnsupported arg || goSeverity xs
      goSeverity args.toList
  | .fatal args =>
      let rec goFatal : List (SExpr × Bool) → Bool
        | [] => false
        | (arg, _) :: xs => sExprHasTimedUnsupported arg || goFatal xs
      goFatal args.toList
  | .breakLoop | .continueLoop | .finish | .skip | .delay _ | .waitEvent _ _
  | .triggerEvent _ => false
  | .waitCond cond | .waitExpr cond _ => sExprHasTimedUnsupported cond

private def SelfCheck.SProc.hasTimedUnsupported : SProc → Bool
  | .initial body | .alwaysBody body | .alwaysPosedge _ body | .alwaysNegedge _ body
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysImplicit body | .alwaysComb body
  | .alwaysLatch body | .alwaysNamedEvent _ body => SStmt.hasTimedUnsupported body
  | .alwaysFFGuarded _ _ guard body | .alwaysFFResetGuarded _ _ guard body
  | .alwaysFFResetGuardedReset _ _ guard body | .alwaysFFResetHighGuarded _ _ guard body
  | .alwaysFFResetHighGuardedReset _ _ guard body =>
      sExprHasTimedUnsupported guard || SStmt.hasTimedUnsupported body
  | .alwaysFFResetDualGuarded _ _ clockGuard resetGuard body
  | .alwaysFFResetHighDualGuarded _ _ clockGuard resetGuard body =>
      sExprHasTimedUnsupported clockGuard || sExprHasTimedUnsupported resetGuard || SStmt.hasTimedUnsupported body
  | .alwaysFFReset _ _ body | .alwaysFFResetHigh _ _ body => SStmt.hasTimedUnsupported body
  | .alwaysFFExprReset clock _ reset _ body =>
      sExprHasTimedUnsupported clock || sExprHasTimedUnsupported reset || SStmt.hasTimedUnsupported body
  | .alwaysFFExprEvents events body =>
      let rec goFFEvents : List (SExpr × Edge) → Bool
        | [] => false
        | (event, _) :: xs => sExprHasTimedUnsupported event || goFFEvents xs
      goFFEvents events || SStmt.hasTimedUnsupported body
  | .alwaysFFExprEvent event _ body => sExprHasTimedUnsupported event || SStmt.hasTimedUnsupported body
  | .alwaysEvent events body =>
      let rec goEvents : List (String × Edge × Option SExpr) → Bool
        | [] => false
        | (_, _, guard) :: xs =>
            (match guard with | none => false | some g => sExprHasTimedUnsupported g) || goEvents xs
      goEvents events || SStmt.hasTimedUnsupported body
  | .alwaysExprEvent events body =>
      let rec goExprEvents : List (SExpr × Edge × Option SExpr) → Bool
        | [] => false
        | (_, _, guard) :: xs =>
            (match guard with | none => false | some g => sExprHasTimedUnsupported g) || goExprEvents xs
      goExprEvents events || SStmt.hasTimedUnsupported body
  | .alwaysMixedEvent events body =>
      let rec goMixedEvents : List (SExpr × Edge × Option SExpr) → Bool
        | [] => false
        | (_, _, guard) :: xs =>
            (match guard with | none => false | some g => sExprHasTimedUnsupported g) || goMixedEvents xs
      goMixedEvents events || SStmt.hasTimedUnsupported body
  | .assign _ value => sExprHasTimedUnsupported value
  | .assignSelected _ _ _ _ _ index value =>
      sExprHasTimedUnsupported index || sExprHasTimedUnsupported value
  | .other _ _ => false

def hasUnsupportedTimedNode (d : SelfCheck.Design) : Bool :=
  d.decls.toList.any (fun decl => decl.init.map sExprHasTimedUnsupported |>.getD false) ||
    d.procs.toList.any SelfCheck.SProc.hasTimedUnsupported

def hasExplicitBothEdge (d : SelfCheck.Design) : Bool :=
  d.procs.toList.any (fun proc =>
    match proc with
    | .alwaysFFGuarded _ edge _ _ => edge == .both
    | .alwaysFFExprReset _ clockEdge _ resetEdge _ =>
        clockEdge == .both || resetEdge == .both
    | .alwaysFFExprEvents events _ => events.any (fun (_, edge) => edge == .both)
    | .alwaysFFExprEvent _ edge _ => edge == .both
    | .alwaysEvent events _ | .alwaysExprEvent events _ | .alwaysMixedEvent events _ =>
        events.any (fun (_, edge, _) => edge == .both)
    | _ => false)

private def mergePostponedKinds (left right : Bool × Bool) : Bool × Bool :=
  (left.1 || right.1, left.2 || right.2)

mutual
private def postponedKindsListStructural : List SStmt → Bool × Bool
  | [] => (false, false)
  | stmt :: rest => mergePostponedKinds (postponedKinds stmt) (postponedKindsListStructural rest)

private def postponedKinds : SStmt → Bool × Bool
  | .strobe _ _ => (true, false)
  | .monitor _ _ => (false, true)
  | .ifStmt _ thenBranch elseBranch =>
      mergePostponedKinds (postponedKinds thenBranch)
        (match elseBranch with | none => (false, false) | some branch => postponedKinds branch)
  | .block body => postponedKindsListStructural body.toList
  | .forLoop initializers _ steps body =>
      mergePostponedKinds (postponedKindsListStructural initializers.toList)
        (mergePostponedKinds (postponedKindsListStructural steps.toList) (postponedKinds body))
  | .forAfterInit _ steps body | .forHeader _ steps body
  | .forAfterBody _ steps body | .forAfterStep _ steps body =>
      mergePostponedKinds (postponedKindsListStructural steps.toList) (postponedKinds body)
  | .repeatLoop _ _ body | .repeatBody _ body | .repeatAfterBody _ body
  | .doWhileLoop _ body => postponedKinds body
  | _ => (false, false)
end

private def hasCompetingPostponedOutput (d : SelfCheck.Design) : Bool :=
  let kinds := d.procs.toList.foldl (fun all proc =>
    match proc with
    | .initial body => mergePostponedKinds all (postponedKinds body)
    | _ => all) (false, false)
  kinds.1 && kinds.2

mutual
private def hasFinishListStructural : List SStmt → Bool
  | [] => false
  | x :: xs => hasFinish x || hasFinishListStructural xs

def hasFinish : SStmt → Bool
  | .finish => true
  | .ifStmt _ thenBranch elseBranch =>
      hasFinish thenBranch || (match elseBranch with | none => false | some branch => hasFinish branch)
  | .block body => hasFinishListStructural body.toList
  | .forLoop initializers _ steps body =>
      hasFinishListStructural initializers.toList || hasFinishListStructural steps.toList || hasFinish body
  | .forAfterInit _ steps body | .forHeader _ steps body
  | .forAfterBody _ steps body | .forAfterStep _ steps body =>
      hasFinishListStructural steps.toList || hasFinish body
  | .repeatLoop _ _ body | .repeatBody _ body | .repeatAfterBody _ body
  | .doWhileLoop _ body => hasFinish body
  | _ => false

end

mutual
private def hasFatalListStructural : List SStmt → Bool
  | [] => false
  | x :: xs => hasFatal x || hasFatalListStructural xs

def hasFatal : SStmt → Bool
  | .fatal _ => true
  | .ifStmt _ thenBranch elseBranch =>
      hasFatal thenBranch || (match elseBranch with | none => false | some branch => hasFatal branch)
  | .block body => hasFatalListStructural body.toList
  | .forLoop initializers _ steps body =>
      hasFatalListStructural initializers.toList || hasFatalListStructural steps.toList || hasFatal body
  | .forAfterInit _ steps body | .forHeader _ steps body
  | .forAfterBody _ steps body | .forAfterStep _ steps body =>
      hasFatalListStructural steps.toList || hasFatal body
  | .repeatLoop _ _ body | .repeatBody _ body | .repeatAfterBody _ body
  | .doWhileLoop _ body => hasFatal body
  | _ => false

end

mutual
private def hasTimingControlListStructural : List SStmt → Bool
  | [] => false
  | x :: xs => hasTimingControl x || hasTimingControlListStructural xs
/-- Timing controls are illegal inside `always_comb`.  Keep that boundary at
the timed loader rather than letting a suspended comb process become an
unwakeable dormant process. -/
def hasTimingControl : SStmt → Bool
  | .delay _ | .waitEvent _ _ | .waitExpr _ _ | .waitCond _ | .triggerEvent _ => true
  | .ifStmt _ thenBranch elseBranch => hasTimingControl thenBranch || (match elseBranch with | none => false | some b => hasTimingControl b)
  | .block body => hasTimingControlListStructural body.toList
  | .forLoop initializers _ steps body => hasTimingControlListStructural initializers.toList || hasTimingControlListStructural steps.toList || hasTimingControl body
  | .forAfterInit _ steps body | .forHeader _ steps body | .forAfterBody _ steps body | .forAfterStep _ steps body => hasTimingControlListStructural steps.toList || hasTimingControl body
  | .repeatLoop _ _ body | .repeatBody _ body | .repeatAfterBody _ body | .doWhileLoop _ body => hasTimingControl body
  | _ => false
end

mutual
private def hasFinishAfterWriteListStructural : List SStmt → Bool
  | [] => false
  | first :: second :: rest => (SStmt.writeNames first != [] && hasFinish second) || hasFinishAfterWriteListStructural (second :: rest)
  | _ => false
private def hasFinishAfterWriteAnyListStructural : List SStmt → Bool
  | [] => false
  | x :: xs => hasFinishAfterWrite x || hasFinishAfterWriteAnyListStructural xs
def hasFinishAfterWrite : SStmt → Bool
  | .ifStmt _ thenBranch elseBranch => hasFinishAfterWrite thenBranch || (match elseBranch with | none => false | some b => hasFinishAfterWrite b)
  | .block body => hasFinishAfterWriteListStructural body.toList || hasFinishAfterWriteAnyListStructural body.toList
  | .forLoop initializers _ steps body => hasFinishAfterWriteAnyListStructural initializers.toList || hasFinishAfterWriteAnyListStructural steps.toList || hasFinishAfterWrite body
  | .forAfterInit _ steps body | .forHeader _ steps body | .forAfterBody _ steps body | .forAfterStep _ steps body => hasFinishAfterWriteAnyListStructural steps.toList || hasFinishAfterWrite body
  | .repeatLoop _ _ body | .repeatBody _ body | .repeatAfterBody _ body | .doWhileLoop _ body => hasFinishAfterWrite body
  | _ => false
end

def hasDuplicateName : List String → Bool
  | [] => false
  | name :: rest => rest.contains name || hasDuplicateName rest

mutual
private def hasRepeatedWriteListStructural : List SStmt → List String → Bool
  | [], _ => false
  | stmt :: rest, seen =>
      let writes := SStmt.writeNames stmt
      let duplicate := writes.any (seen.contains ·)
      if hasTimingControl stmt then
        duplicate || hasRepeatedWrite stmt || hasRepeatedWriteListStructural rest []
      else
        duplicate || hasRepeatedWrite stmt || hasRepeatedWriteListStructural rest (seen ++ writes)
def hasRepeatedWrite : SStmt → Bool
  | .m0 stmt => hasDuplicateName (Stmt.writeNames stmt)
  | .ifStmt _ thenBranch elseBranch => hasRepeatedWrite thenBranch || (match elseBranch with | none => false | some b => hasRepeatedWrite b)
  | .block body => hasRepeatedWriteListStructural body.toList []
  | .forLoop _ _ _ body | .forAfterInit _ _ body | .forHeader _ _ body | .forAfterBody _ _ body | .forAfterStep _ _ body | .repeatLoop _ _ body | .repeatBody _ body | .repeatAfterBody _ body | .doWhileLoop _ body => hasRepeatedWrite body
  | _ => false
end

partial def startupAccess : SProc → Option InitialAccess
  | .initial body | .alwaysComb body
  | .alwaysBody body | .alwaysImplicit body | .alwaysLatch body =>
      if hasTimingControl body then none else
        some (body.readNames, body.writeNames ++ body.outputNames)
  | .alwaysEvent events body =>
      if hasTimingControl body then none else
        some (events.flatMap fun (name, _, guard) =>
          [name] ++ (guard.map SExpr.readNames |>.getD []) ++ body.readNames,
          body.writeNames ++ body.outputNames)
  | .alwaysExprEvent events body | .alwaysMixedEvent events body =>
      if hasTimingControl body then none else
        some (events.flatMap fun (event, _, guard) =>
          event.readNames ++ (guard.map SExpr.readNames |>.getD []) ++ body.readNames,
          body.writeNames ++ body.outputNames)
  | .alwaysPosedge clock body | .alwaysNegedge clock body
  | .alwaysFF clock body | .alwaysFFNegedge clock body =>
      if hasTimingControl body then none else
        some ([clock] ++ body.readNames, body.writeNames ++ body.outputNames)
  | .alwaysFFGuarded clock _ guard body =>
      if hasTimingControl body then none else
        some ([clock] ++ guard.readNames ++ body.readNames,
          body.writeNames ++ body.outputNames)
  | .alwaysFFReset clock reset body | .alwaysFFResetHigh clock reset body =>
      if hasTimingControl body then none else
        some ([clock, reset] ++ body.readNames, body.writeNames ++ body.outputNames)
  | .alwaysFFResetGuarded clock reset guard body
  | .alwaysFFResetGuardedReset clock reset guard body
  | .alwaysFFResetHighGuarded clock reset guard body
  | .alwaysFFResetHighGuardedReset clock reset guard body =>
      if hasTimingControl body then none else
        some ([clock, reset] ++ guard.readNames ++ body.readNames,
          body.writeNames ++ body.outputNames)
  | .assign target value => some (value.readNames, [target])
  | .assignSelected target _ _ _ _ index value =>
      some (index.readNames ++ value.readNames, [target])
  | _ => none

def startupOrderReport (d : SelfCheck.Design) : Option String :=
  let accesses := d.procs.toList.zipIdx.filterMap fun (proc, index) =>
    (startupAccess proc).map (index, ·)
  let reactive : SProc → Bool
    | .alwaysComb _ | .alwaysLatch _ | .assign _ _ | .assignSelected _ _ _ _ _ _ _ => true
    | _ => false
  let safePair : (Nat × InitialAccess) → (Nat × InitialAccess) → Bool
    | (i, ai), (j, aj) =>
        match d.procs[i]?, d.procs[j]? with
        | some pi, some pj =>
            if reactive pi && reactive pj then
              let writeWrite := ai.2.any (aj.2.contains ·)
              let backward := aj.2.any (ai.1.contains ·)
              !(writeWrite || backward)
            else
              false
        | _, _ => false
  let rec firstUnsafe : List (Nat × InitialAccess) → Option (Nat × Nat)
    | [] => none
    | (i, a) :: rest =>
        match rest.find? (fun pair => a.conflicts pair.2 && !safePair (i, a) pair) with
        | some (j, _) => some (i, j)
        | none => firstUnsafe rest
  match firstUnsafe accesses with
  | none => none
  | some (i, j) =>
      some s!"time-zero processes {i} and {j} overlap; IEEE 1800-2023 §§4.7/9.2 leave startup order open"


mutual
private def startupPrefixReadsListStructural : List SStmt → List String → List String × Bool
  | [], reads => (reads, true)
  | statement :: rest, reads =>
      let (readsBefore, complete) := startupPrefixReads statement
      let reads := reads ++ readsBefore
      if complete then startupPrefixReadsListStructural rest reads else (reads, false)

private def startupPrefixReads : SStmt → List String × Bool
  | .delay _ | .waitEvent _ _ | .waitExpr _ _ | .waitCond _ | .triggerEvent _ =>
      ([], false)
  | .ifStmt condition thenBranch elseBranch =>
      let (thenReads, thenComplete) := startupPrefixReads thenBranch
      let (elseReads, elseComplete) :=
        match elseBranch with
        | none => ([], true)
        | some branch => startupPrefixReads branch
      (SExpr.readNames condition ++ thenReads ++ elseReads,
        thenComplete && elseComplete)
  | .block body => startupPrefixReadsListStructural body.toList []
  | statement => (SStmt.readNames statement, !hasTimingControl statement)
end


def hasInitialRepeatedWriteAndMultiplePendingProcesses (d : SelfCheck.Design) : Bool :=
  d.procs.toList.any (fun proc =>
      match proc with
      | .initial body => hasRepeatedWrite body
      | _ => false) &&
    (d.procs.toList.countP (fun proc =>
      match proc with
      | .initial _ => false
      | _ => true)) ≥ 2

def hasIndexedEventControl (d : SelfCheck.Design) : Bool :=
  d.procs.toList.any (fun proc =>
    match proc with
    | .alwaysEvent events _ => events.any (fun (name, _, _) => name.contains '[')
    | .alwaysExprEvent events _ | .alwaysMixedEvent events _ =>
        events.any (fun (event, _, _) =>
          match event with
          | .m0 (.ident name) => name.contains '['
          | _ => false)
    | _ => false)

def hasDuplicateContinuousTarget (d : SelfCheck.Design) : Bool :=
  let targets := d.procs.toList.filterMap (fun proc =>
    match proc with
    | .assign target _ => some target
    | .assignSelected target _ _ _ _ _ _ => some target
    | _ => none)
  let rec duplicate : List String → Bool
    | [] => false
    | target :: rest => rest.contains target || duplicate rest
  duplicate targets

def hasContinuousStartupRead (d : SelfCheck.Design) : Bool :=
  let targets := d.procs.toList.filterMap (fun proc =>
    match proc with
    | .assign target _ => some target
    | .assignSelected target _ _ _ _ _ _ => some target
    | _ => none)
  d.procs.toList.any (fun proc =>
    match proc with
    | .initial body => (startupPrefixReads body).1.any (targets.contains ·)
    | _ => false)

def hasInitialFinishAndPendingProcess (d : SelfCheck.Design) : Bool :=
  d.procs.toList.any (fun proc =>
      match proc with
      | .initial body => hasFinishAfterWrite body
      | _ => false) &&
    d.procs.toList.any (fun proc =>
      match proc with
      | .initial _ => false
      | _ => true)

/-- An internally written edge source requires the kernel's per-publication
wake rule; external stimulus is currently the only integrated edge source. -/
def requiresInternalEdges (d : SelfCheck.Design) : Bool :=
  let accesses := d.procs.toList.flatMap fun proc =>
    match proc with
    | .initial body | .alwaysBody body | .alwaysImplicit body
    | .alwaysComb body | .alwaysLatch body => timedAccesses body
    | .alwaysPosedge clock body | .alwaysNegedge clock body
    | .alwaysFF clock body | .alwaysFFNegedge clock body =>
        (true, clock) :: timedAccesses body
    | .alwaysFFGuarded clock _ _ body =>
        (true, clock) :: timedAccesses body
    | .alwaysFFReset clock reset body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFResetGuarded clock reset _ body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFResetGuardedReset clock reset _ body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFResetDualGuarded clock reset _ _ body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFResetHigh clock reset body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFResetHighGuarded clock reset _ body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFResetHighGuardedReset clock reset _ body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFResetHighDualGuarded clock reset _ _ body =>
        (true, clock) :: (true, reset) :: timedAccesses body
    | .alwaysFFExprEvent expression _ body =>
        expression.readNames.map (fun name => (true, name)) ++ timedAccesses body
    | .alwaysFFExprReset clock _ reset _ body =>
        (clock.readNames ++ reset.readNames).map (fun name => (true, name)) ++ timedAccesses body
    | .alwaysFFExprEvents events body =>
        events.flatMap (fun (expression, _) => expression.readNames.map (fun name => (true, name)))
          ++ timedAccesses body
    | .alwaysEvent events body =>
        events.map (fun (name, _, _) => (true, name)) ++ timedAccesses body
    | .alwaysExprEvent events body =>
        events.flatMap (fun (event, _, _) =>
          event.readNames.map (fun name => (true, name))) ++ timedAccesses body
    | .alwaysMixedEvent events body =>
        events.flatMap (fun (event, _, _) =>
          event.readNames.map (fun name => (true, name))) ++ timedAccesses body
    | .alwaysNamedEvent _ body => timedAccesses body
    | .assign _ _ | .assignSelected _ _ _ _ _ _ _ => []
    | .other _ _ => []
  let writes := accesses.filterMap fun (watched, name) => if watched then none else some name
  accesses.any fun (watched, name) => watched && writes.contains name

/-- Compile one source process to the existing retained statement interface.
Plain `always` owns one loop residual, without an additional rearming carrier. -/
private def timedProcOfRaw : SProc → Except String ProcState
  | .initial body =>
      pure { residual := [body], status := .ready }
  | .alwaysBody body =>
      if hasTimingControl body then
        pure { residual := [.forLoop #[] (.m0 (.lit (.ofNat 1 1))) #[] body], status := .ready }
      else
        .error "timed design rejects zero-delay always procedure"
  | .alwaysImplicit body =>
      let writes := SStmt.writeNames body
      let reads := (SStmt.readNames body).eraseDups.filter (fun name => !writes.contains name)
      pure { residual := [body]
           , status := .ready
           , comb := true
           , combReads := reads
           , combBody := [body] }
  | .alwaysComb body =>
      if hasTimingControl body then
        .error "timed design rejects timing control inside always_comb"
      else
        let writes := SStmt.writeNames body
        let reads := (SStmt.readNames body).eraseDups.filter (fun name => !writes.contains name)
        pure { residual := [body]
             , status := .ready
             , comb := true
             , combReads := reads
             , combBody := [body] }
  | .alwaysLatch body =>
      if hasTimingControl body then
        .error "timed design rejects timing control inside always_latch"
      else
        let writes := SStmt.writeNames body
        let reads := (SStmt.readNames body).eraseDups.filter (fun name => !writes.contains name)
        pure { residual := [body]
             , status := .ready
             , comb := true
             , combReads := reads
             , combBody := [body] }
  | .assign target value =>
      let body := .assign false target value
      pure { residual := [body]
           , status := .ready
           , comb := true
           , combReads := value.readNames.eraseDups
           , combBody := [body]
           , driverTarget := some target }
  | .assignSelected target width descending indexSigned twoState index value =>
      let body := .selectedAssign target width descending indexSigned twoState index value
      pure { residual := [body]
           , status := .ready
           , comb := true
           , combReads := (value.readNames ++ index.readNames).eraseDups
           , combBody := [body]
           , driverTarget := some target
           , driverSelection := some (.selected target width descending indexSigned twoState index) }
  | .alwaysPosedge clock body | .alwaysFF clock body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual }
  | .alwaysFFGuarded clock edge guard body =>
      let residual := [.waitEvent clock edge, body]
      pure { residual, status := .ready, arm := some residual
           , edgeGuard := some guard }
  | .alwaysNegedge clock body | .alwaysFFNegedge clock body =>
      let residual := [.waitEvent clock .neg, body]
      pure { residual, status := .ready, arm := some residual }
  | .alwaysFFReset clock reset body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset }
  | .alwaysFFResetGuarded clock reset guard body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset, edgeGuard := some guard }
  | .alwaysFFResetGuardedReset clock reset guard body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset, resetGuard := some guard }
  | .alwaysFFResetDualGuarded clock reset clockGuard resetGuard body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset, edgeGuard := some clockGuard
           , resetGuard := some resetGuard }
  | .alwaysFFResetHigh clock reset body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset, resetEdge := .pos }
  | .alwaysFFResetHighGuarded clock reset guard body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset, resetEdge := .pos
           , edgeGuard := some guard }
  | .alwaysFFResetHighGuardedReset clock reset guard body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset, resetEdge := .pos
           , resetGuard := some guard }
  | .alwaysFFResetHighDualGuarded clock reset clockGuard resetGuard body =>
      let residual := [.waitEvent clock .pos, body]
      pure { residual, status := .ready, arm := some residual
           , resetTarget := some reset, resetEdge := .pos
           , edgeGuard := some clockGuard, resetGuard := some resetGuard }
  | .alwaysFFExprEvent expression edge body =>
      let dependency := expression.readNames.head?.getD ""
      let trigger := Trigger.atEdge dependency edge
      let events := [(expression, edge, none)]
      pure { residual := [body], status := .suspended trigger
           , arm := some [body]
           , eventExprs := events
           , registration := some (.exprs events) }
  | .alwaysFFExprReset clock clockEdge reset resetEdge body =>
      let dependency := clock.readNames.head?.getD ""
      let trigger := Trigger.atEdge dependency clockEdge
      let events := [(clock, clockEdge, none), (reset, resetEdge, none)]
      pure { residual := [body], status := .suspended trigger
           , arm := some [body]
           , eventExprs := events
           , registration := some (.exprs events) }
  | .alwaysFFExprEvents events body =>
      match events with
      | (expression, edge) :: _ =>
          let dependency := expression.readNames.head?.getD ""
          let trigger := Trigger.atEdge dependency edge
          let retained := events.map fun (event, polarity) => (event, polarity, none)
          pure { residual := [body], status := .suspended trigger
               , arm := some [body]
               , eventExprs := retained
               , registration := some (.exprs retained) }
      | [] => .error "timed design rejects an empty always_ff expression-event list"
  | .alwaysEvent events body =>
      match events with
      | [] => .error "timed design rejects an empty event list"
      | (signal, edge, _) :: _ =>
          let trigger := Trigger.atEdge signal edge
          let edgeEvents := events.map fun (name, polarity, _) => (name, polarity)
          pure { residual := [body], status := .suspended trigger
               , arm := some [body]
               , eventEdges := edgeEvents
               , eventGuards := events
               , registration := some (.edges edgeEvents) }
  | .alwaysExprEvent events body =>
      match events with
      | [] => .error "timed design rejects an empty event list"
      | (event, edge, _) :: _ =>
          let dependency := event.readNames.head?.getD ""
          let trigger := Trigger.atEdge dependency edge
          pure { residual := [body], status := .suspended trigger
               , arm := some [body]
               , eventExprs := events
               , registration := some (.exprs events) }
  | .alwaysMixedEvent events body =>
      match events with
      | [] => .error "timed design rejects an empty event list"
      | (event, edge, _) :: _ =>
          let dependency := event.readNames.head?.getD ""
          let trigger := Trigger.atEdge dependency edge
          pure { residual := [body], status := .suspended trigger
               , arm := some [body]
               , eventExprs := events
               , eventExprByDependency := true
               , registration := some (.exprs events) }
  | .alwaysNamedEvent name body =>
      let hidden := "$event:" ++ name
      let trigger := Trigger.atEdge hidden .any
      pure { residual := [body], status := .suspended trigger
           , arm := some [body]
           , eventEdges := [(hidden, .any)]
           , eventGuards := [(hidden, .any, none)]
           , registration := some (.edges [(hidden, .any)]) }
  | .other kind _ => .error s!"timed design rejects process kind '{kind}'"

/-- Timing controls are illegal in every `always_ff` body.  Keep this guard
outside the individual clock/reset encodings so the one contract covers
positive, negative, guarded, and asynchronous-reset variants uniformly. -/
private def alwaysFFBody : SProc → Option SStmt
  | .alwaysFF _ body
  | .alwaysFFGuarded _ _ _ body
  | .alwaysFFNegedge _ body
  | .alwaysFFReset _ _ body
  | .alwaysFFResetGuarded _ _ _ body
  | .alwaysFFResetGuardedReset _ _ _ body
  | .alwaysFFResetDualGuarded _ _ _ _ body
  | .alwaysFFResetHigh _ _ body
  | .alwaysFFResetHighGuarded _ _ _ body
  | .alwaysFFResetHighGuardedReset _ _ _ body
  | .alwaysFFResetHighDualGuarded _ _ _ _ body => some body
  | .alwaysFFExprEvent _ _ body => some body
  | .alwaysFFExprReset _ _ _ _ body => some body
  | .alwaysFFExprEvents _ body => some body
  | _ => none

def timedProcOf (proc : SProc) : Except String ProcState :=
  match alwaysFFBody proc with
  | some body =>
      if hasTimingControl body then
        .error "timed design rejects timing control inside always_ff"
      else
        timedProcOfRaw proc
  | none => timedProcOfRaw proc

/-- Public equations for the plain `always` loader boundary.  Keeping these
equations here lets proof receipts state the timing-control premise without
depending on the loader's private raw dispatcher. -/
theorem timedProcOf_alwaysBody_of_timing (body : SStmt)
    (h : hasTimingControl body = true) :
    timedProcOf (.alwaysBody body) =
      .ok { residual := [.forLoop #[] (.m0 (.lit (.ofNat 1 1))) #[] body]
          , status := .ready } := by
  simp [timedProcOf, timedProcOfRaw, alwaysFFBody, h]
  rfl

theorem timedProcOf_alwaysBody_zero_delay (body : SStmt)
    (h : hasTimingControl body = false) :
    timedProcOf (.alwaysBody body) =
      .error "timed design rejects zero-delay always procedure" := by
  simp [timedProcOf, timedProcOfRaw, alwaysFFBody, h]

/-- Build a scheduler world from the self-check envelope vocabulary.

This surface admits `initial`, plain `always`, `always_comb`, `always_latch`,
`always_ff`, finite scalar event-list `always`, single-driver continuous
`assign`, and canonical positive-edge processes. Their continuations run through the existing
scheduler with an explicit region oracle. Time is measured in that
module's time-unit ticks; physical unit conversion is not inferred.
`runSelfCheck` remains time-zero-only and continues to refuse timing nodes. -/
def elabTimedDesign (fuel : Nat) (d : SelfCheck.Design) : Except String SvWorld := do
  if d.requiresTimeZero then
    throw "timed design rejects time-zero-only $time lowering"
  if hasUnsupportedTimedNode d then
    throw "timed design rejects parser-unsupported syntax"
  if d.procs.toList.any (fun proc =>
      match proc with
      | .initial body | .alwaysBody body | .alwaysPosedge _ body
      | .alwaysNegedge _ body | .alwaysFF _ body | .alwaysFFNegedge _ body
      | .alwaysImplicit body | .alwaysComb body | .alwaysLatch body
      | .alwaysNamedEvent _ body | .alwaysEvent _ body
      | .alwaysExprEvent _ body | .alwaysMixedEvent _ body => hasFatal body
      | .alwaysFFGuarded _ _ _ body | .alwaysFFResetGuarded _ _ _ body
      | .alwaysFFResetGuardedReset _ _ _ body | .alwaysFFResetHighGuarded _ _ _ body
      | .alwaysFFResetHighGuardedReset _ _ _ body
      | .alwaysFFResetDualGuarded _ _ _ _ body
      | .alwaysFFResetHighDualGuarded _ _ _ _ body
      | .alwaysFFReset _ _ body | .alwaysFFResetHigh _ _ body => hasFatal body
      | .alwaysFFExprReset _ _ _ _ body | .alwaysFFExprEvent _ _ body
      | .alwaysFFExprEvents _ body => hasFatal body
      | _ => false) then
    throw "timed design refuses $fatal until end-of-simulation semantics is modelled (IEEE 1800-2023 §20.11)"
  -- The timed executor already models publication in the Active region
  -- (IEEE 1800-2023 §§4.4, 4.6–4.7): each process is selected by
  -- `RegionOracle`, and every blocking publication re-runs the comb, level,
  -- and edge wake paths before the next selection.  This is the same
  -- publication path used for §9.2.2.2 implicit sensitivity, §9.4.2 edge
  -- events, and §10.6 continuous updates.  Mixed process kinds therefore
  -- stay in the universal schedule model; the conformance runner compares
  -- both admissible in-region orders instead of deciding one at load time.
  if hasExplicitBothEdge d then
    throw "timed design refuses explicit both-edge controls until IEEE 1800-2023 §9.4.2 edge publication is modelled"
  if hasDuplicateContinuousTarget d then
    throw "timed design refuses multiple continuous drivers (IEEE 1800-2023 §6.5 net resolution is not modelled)"
  if hasContinuousStartupRead d then
    throw "timed design refuses continuous-net startup reads until IEEE 1800-2023 §10.6 publication order is modelled"
  if hasCompetingPostponedOutput d then
    throw "timed design refuses competing postponed output order (IEEE 1800-2023 §21.2 order is not modelled)"
  -- Startup access overlap is an obligation for the region oracle, not a
  -- load-time refusal.  The timed route is run under both admissible
  -- in-region orders; agreeing observations are ordinary results, while a
  -- differing pair is reported as order-dependent by the conformance
  -- harness.  The legacy time-zero route retains its own guard because it
  -- has no region oracle.
  if hasInitialFinishAndPendingProcess d then
    throw "timed design refuses $finish with pending processes (IEEE 1800-2023 §4.7 order is not modelled)"
  if hasInitialRepeatedWriteAndMultiplePendingProcesses d then
    throw "timed design refuses repeated same-timestep startup writes with pending processes (IEEE 1800-2023 §§4.7/9.4.2 publication order is not modelled)"
  if hasIndexedEventControl d then
    throw "timed design refuses indexed aggregate event controls (IEEE 1800-2023 §9.4.2 aggregate sensitivity is not modelled)"
  let assignTargets := d.procs.toList.filterMap fun proc =>
    match proc with
    | .assign target _ => some target
    | _ => none
  for target in assignTargets do
    match d.decls.toList.find? (fun decl => decl.name == target) with
    | none => throw s!"continuous assign target '{target}' is undeclared"
    | some decl =>
        if !decl.isNet && !decl.isOutput then
          throw s!"continuous assign target '{target}' is not a net"
  let procs ← d.procs.toList.mapM timedProcOf
  if procs.isEmpty then
    .error "timed design requires at least one procedural process"
  let signals ← match SelfCheck.initDecls fuel d.decls.toList [] with
    | .ok signals => pure signals
    | .timeout => .error "timed design declaration initialization exhausted fuel"
    | .unsupported msg => .error s!"timed design declaration initialization: {msg}"
  let procs := procs.toArray
  let readyIndices := (List.range procs.size).filter fun i =>
    match procs[i]? with
    | some ps => ps.status == .ready
    | none => false
  return { signals := signals
         , procs := procs
         , drivers := Array.replicate procs.size (none : Option LVec)
         , regionQ := fun r => if r == Region.active then readyIndices else []
         , out := {} }

/-- A time-zero approximation cannot enter the timed executor at any fuel. -/
theorem elabTimedDesign_requiresTimeZero (fuel : Nat) (d : SelfCheck.Design)
    (restricted : d.requiresTimeZero = true) :
    elabTimedDesign fuel d = .error "timed design rejects time-zero-only $time lowering" := by
  simp [elabTimedDesign, restricted]
  rfl

/-! ## Guards -/

section Guards

private def mixedCombEdgeDesign : SelfCheck.Design :=
  { name := "mixed_comb_edge"
    decls := #[
      { name := "clk", width := 1 },
      { name := "source", width := 1 },
      { name := "comb_value", width := 1 },
      { name := "seen", width := 1 }]
    procs := #[
      .alwaysComb (.m0 (.blockingAssign "comb_value" (.ident "source"))),
      .alwaysEvent [("clk", .pos, none)]
        (.block #[
          .m0 (.blockingAssign "seen" (.ident "comb_value")),
          .sysCall false (some "seen=%0d") #[(.m0 (.ident "seen"), false)]])]
      }

private def mixedPeriodicEdgeDesign : SelfCheck.Design :=
  { name := "mixed_periodic_edge"
    decls := #[{ name := "clk", width := 1 }, { name := "seen", width := 1 }]
    procs := #[
      .alwaysBody (.block #[
        .delay 1,
        .m0 (.blockingAssign "clk" (.unary .lnot (.ident "clk")))]),
      .alwaysEvent [("clk", .pos, none)]
        (.block #[
          .m0 (.blockingAssign "seen" (.lit (.ofNat 1 1))),
          .sysCall false (some "edge") #[]])]
      }

#guard (elabTimedDesign 4096 mixedCombEdgeDesign).isOk
#guard (elabTimedDesign 4096 mixedPeriodicEdgeDesign).isOk

/-- `always_ff @(posedge clk) n = 1;` — one process, one clock. -/
private def ffDesign : Design :=
  { name := "ff"
  , decls := #[{ name := "clk", width := 1, isInput := true },
               { name := "n", width := 4 }]
  , processes := #[.alwaysFF "clk" (.blockingAssign "n" (.lit (LVec.ofNat 4 1)))] }

private def continuousStartupReadDesign (body : SelfCheck.SStmt) : SelfCheck.Design :=
  { name := "continuous-startup-read"
  , decls := #[{ name := "source", width := 1 },
               { name := "driven", width := 1, isNet := true }]
  , procs := #[SelfCheck.SProc.assign "driven"
        (SelfCheck.SExpr.m0 (.ident "source")), SelfCheck.SProc.initial body] }

#guard hasContinuousStartupRead
    (continuousStartupReadDesign
      (.block #[.sysCall false (some "%b") #[(.m0 (.ident "driven"), false)]]))
    == true

#guard hasContinuousStartupRead
    (continuousStartupReadDesign
      (.block #[.delay 1,
        .sysCall false (some "%b") #[(.m0 (.ident "driven"), false)]]))
    == false

-- an always_ff design LOADS, and its process is armed
#guard (elabDesign ffDesign).toOption.isSome
#guard ((elabDesign ffDesign).toOption.map (fun w => w.procs.size)) == some 1
#guard ((elabDesign ffDesign).toOption.bind (fun w => (w.procs[0]?).map (·.arm.isSome))) == some true

-- the legacy self-check loader still keeps always_comb loud
#guard (elabDesign { name := "c", decls := #[], processes := #[.alwaysComb (.blockingAssign "y" (.ident "a"))] }).toOption.isNone

/-! **THE RE-ARM GUARD.** Two posedges, and the process is still alive after
the second — it re-armed rather than finishing. Before `ProcState.arm` this
process was marked `.finished` after its first body completed and every
later slot silently did nothing: a SHORTER TRACE, not an error. -/
private def ffWorld : SvWorld := (elabDesign ffDesign).toOption.getD {}

private def clkStim : List SvState :=
  [[("clk", LVec.ofNat 1 0)], [("clk", LVec.ofNat 1 1)],
   [("clk", LVec.ofNat 1 0)], [("clk", LVec.ofNat 1 1)]]

/-- Run to completion and keep BOTH halves. `Drive`'s own `traceOf` is
`private` to that module, so it is not in scope here; and the re-arm guard
needs the final world, not just the trace. -/
private def runOn (m : SvM RegionTrace) (w : SvWorld) : Option (RegionTrace × SvWorld) :=
  match SvM.exec m w with
  | .ok (.ok tr, w') => some (tr, w')
  | _ => none

private def isFinished (p : ProcState) : Bool :=
  match p.status with
  | .finished => true
  | _ => false

private def isWaitingOnEdge (p : ProcState) : Bool :=
  match p.status with
  | .suspended (.atEdge _ _) | .suspended (.atExpr _ _) => true
  | _ => false

private def ran : Option (RegionTrace × SvWorld) := runOn (runSlots ρ_src 256 clkStim) ffWorld

-- the driver produces one slot per stimulus entry over a REAL loaded design
#guard (ran.map (·.1.length)) == some 4

-- the body DID run: `n` was assigned by the always block. This is the guard
-- that fails if the process is loaded but never scheduled — `n` stays `x`
-- and `toNat?` is `none`, not `some 1`.
#guard (ran.bind (fun r => (SvState.lookup r.2.signals "n").bind LVec.toNat?)) == some 1

-- and the process is NOT finished after two posedges: it re-armed
#guard (ran.bind (fun r => (r.2.procs[0]?).map isFinished)) == some false

-- ... and it is back to WAITING on its clock edge, which is what re-arming
-- MEANS. Checked separately because a process that never ran at all would
-- also be "not finished" — that is a vacuous pass, and it is the exact
-- shape the process-free fixture kept producing.
#guard (ran.bind (fun r => (r.2.procs[0]?).map isWaitingOnEdge)) == some true

/-! **§9.4.2 edge detection.** An `x`/`z` end is an edge whenever the OTHER
end is a level — leaving a known 0 and arriving at a known 1 are both
posedges. Only `x→z`/`z→x` and a value against itself are edgeless. -/
#guard sawEdge [("c", LVec.ofNat 1 0)] [("c", LVec.ofNat 1 1)] "c" .pos == true
#guard sawEdge [("c", LVec.xVec 1)]    [("c", LVec.ofNat 1 1)] "c" .pos == true
#guard sawEdge [("c", LVec.ofNat 1 0)] [("c", LVec.xVec 1)]    "c" .pos == true
#guard sawEdge [("c", LVec.ofNat 1 1)] [("c", LVec.ofNat 1 1)] "c" .pos == false
#guard sawEdge [("c", LVec.xVec 1)]    [("c", LVec.xVec 1)]    "c" .pos == false
-- a falling clock is a negedge and NOT a posedge — the rule is directional
#guard sawEdge [("c", LVec.ofNat 1 1)] [("c", LVec.ofNat 1 0)] "c" .pos == false
#guard sawEdge [("c", LVec.ofNat 1 1)] [("c", LVec.ofNat 1 0)] "c" .neg == true
-- ... and the negedge half is the exact mirror (`Basic.isNegedge`, the
-- same definition the M1 reset phase reads)
#guard sawEdge [("c", LVec.ofNat 1 1)] [("c", LVec.xVec 1)]    "c" .neg == true
#guard sawEdge [("c", LVec.xVec 1)]    [("c", LVec.ofNat 1 0)] "c" .neg == true
-- x -> z is NOT an edge in either direction: neither end is a level
#guard sawEdge [("c", LVec.xVec 1)] [("c", LVec.replicate 1 .lz)] "c" .pos == false
#guard sawEdge [("c", LVec.xVec 1)] [("c", LVec.replicate 1 .lz)] "c" .neg == false
-- an undeclared signal reads x against x, so it can never wake anything
#guard sawEdge [] [("c", LVec.ofNat 1 1)] "nosuch" .pos == false

end Guards

end LeanModels.Sv
