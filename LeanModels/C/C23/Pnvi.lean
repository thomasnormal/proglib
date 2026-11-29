import LeanModels.C.C23.Stmt

/-!
# PNVI-ae stage (a): explicit state and changed-syntax boundary

This stage records the state that later pointer/integer stages will thread.
It does not alter the evaluator. `pnviChangedExpr` is a parser-AST predicate,
so the old evaluator remains the definition for every expression outside the
predicate's syntax set.
-/

namespace LeanModels.C.C23

open LeanModels.C

/-- Syntax whose meaning changes when the PNVI-ae state is available. The
predicate consumes clang's ingested AST nodes through `Expr.subexprs` and does
not inspect or reparse source text. -/
def pnviChangedExpr (e : LeanModels.C.Expr) : Bool :=
  LeanModels.C.Expr.subexprs e |>.any fun node =>
    match node with
    | .implicitCast castKind .. | .cast castKind .. =>
        castKind == "PointerToIntegral" || castKind == "IntegralToPointer"
    | .binop op .. => op == "==" || op == "!="
    | _ => false

def pnviChangedStmt (s : LeanModels.C.Stmt) : Bool :=
  LeanModels.C.Stmt.ownExprs s |>.any pnviChangedExpr

def PNVIState.expose (state : PNVIState) (p : Ptr) : PNVIState :=
  match p.obj with
  | none => state
  | some object =>
      let evidence := (p.exposedAddress, object)
      if state.exposed.contains evidence then state
      else { state with exposed := evidence :: state.exposed }

def PNVIState.isExposed (state : PNVIState) (p : Ptr) : Bool :=
  match p.obj with
  | none => true
  | some object => state.exposed.contains (p.exposedAddress, object)

/-- Memory equality for PNVI transitions. Every byte, object identity, parser
type fact, cursor, compound-object identity, placement, stdout byte, and
allocation fact is fixed. Only the PNVI exposure state may change. -/
def Mem.sameExceptPNVI (before after : Mem) : Prop :=
  before.objs = after.objs ∧
  before.structuredTypes = after.structuredTypes ∧
  before.stdout = after.stdout ∧
  before.vaCursors = after.vaCursors ∧
  before.compoundObjects = after.compoundObjects ∧
  before.placements = after.placements

def Mem.withPNVI (m : Mem) (state : PNVIState) : Mem :=
  { m with pnvi := state }

/-- C23 §6.3.2.3p6 pointer-to-integer transition. The value retains its
provenance token while the state records the exposed address/object pair. -/
def PNVIState.pointerToInteger (state : PNVIState) (p : Ptr) : PNVIState × CVal :=
  (state.expose p, .ptrInt p)

theorem Mem.withPNVI_sameExceptPNVI (m : Mem) (state : PNVIState) :
    m.sameExceptPNVI (m.withPNVI state) := by
  simp [Mem.sameExceptPNVI, Mem.withPNVI]

def evalPointerToInteger (p : Ptr) : EvalM CVal := do
  let m ← get
  let (state, value) := m.pnvi.pointerToInteger p
  set (m.withPNVI state)
  pure value

structure PNVIInvariant {α : Type} (x : EvalM α) : Prop where
  out : ∀ (m : Mem) (r : Except Refusal α) (m' : Mem),
    x m = .ok (r, m') → m.sameExceptPNVI m'

theorem evalPointerToInteger_pnviInvariant (p : Ptr) :
    PNVIInvariant (evalPointerToInteger p) := by
  constructor
  intro m r m' h
  simp [evalPointerToInteger, PNVIState.pointerToInteger] at h
  cases h
  exact Mem.withPNVI_sameExceptPNVI m _

/-- Changed-syntax evaluator layer. Pointer-to-integer casts use the PNVI
state transition. Every other parser node delegates to the legacy evaluator
until its own PNVI stage is admitted. -/
def evalExprPNVI (ctx : Ctx) : LeanModels.C.Expr → EvalM CVal
  | .implicitCast "PointerToIntegral" sub _ _ _
  | .cast "PointerToIntegral" sub _ _ _ => do
      let value ← evalExpr ctx sub
      match value with
      | .ptr p => evalPointerToInteger p
      | _ => refuseUnsupported "pointer-to-integer PNVI transition requires an object pointer"
  | e => evalExpr ctx e

inductive EvalMode where
  | legacy
  | pnvi
deriving Repr, Inhabited, BEq, DecidableEq

def evalExprMode (mode : EvalMode) (ctx : Ctx) (e : LeanModels.C.Expr) : EvalM CVal :=
  match mode with
  | .legacy => evalExpr ctx e
  | .pnvi => evalExprPNVI ctx e

theorem evalExprMode_legacy (ctx : Ctx) (e : LeanModels.C.Expr) :
    evalExprMode .legacy ctx e = evalExpr ctx e := by
  rfl

theorem evalExprMode_legacy_memInvariant (ctx : Ctx) (e : LeanModels.C.Expr)
    (h : Expr.isPure e = true) :
    MemInvariant (evalExprMode .legacy ctx e) := by
  simpa [evalExprMode] using evalExpr_memInvariant ctx e h

def pnviChangedExpr_decidable (e : LeanModels.C.Expr) : Decidable (pnviChangedExpr e = true) :=
  inferInstance

def pnviChangedStmt_decidable (s : LeanModels.C.Stmt) : Decidable (pnviChangedStmt s = true) :=
  inferInstance

end LeanModels.C.C23
