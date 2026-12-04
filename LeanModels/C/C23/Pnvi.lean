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

theorem Mem.sameExceptPNVI_trans {m₁ m₂ m₃ : Mem}
    (h₁ : m₁.sameExceptPNVI m₂) (h₂ : m₂.sameExceptPNVI m₃) :
    m₁.sameExceptPNVI m₃ := by
  exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1,
    h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.1.trans h₂.2.2.2.1,
    h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
    h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

namespace PNVIInvariant

variable {α β : Type}

theorem refuseUnsupported (what : String) :
    PNVIInvariant (LeanModels.C.C23.refuseUnsupported what : EvalM α) := by
  constructor
  intro m r m' h
  rw [EvalM.run_refuseUnsupported] at h
  simp at h

theorem pure (a : α) : PNVIInvariant (pure a : EvalM α) := by
  constructor
  intro m r m' h
  rw [SemMWith.run_pure] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  cases h.2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bind {x : EvalM α} {f : α → EvalM β}
    (hx : PNVIInvariant x) (hf : ∀ a, PNVIInvariant (f a)) :
    PNVIInvariant (x >>= f) := by
  constructor
  intro m r m' h
  cases hxm : x m with
  | error l =>
      rw [SemMWith.run_bind_loud hxm] at h
      simp at h
  | ok p =>
      obtain ⟨r₀, m₀⟩ := p
      have hm₀ := hx.out m r₀ m₀ hxm
      cases r₀ with
      | error e =>
          rw [SemMWith.run_bind_raise hxm] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.symm ▸ hm₀
      | ok a =>
          rw [SemMWith.run_bind_ok hxm] at h
          exact Mem.sameExceptPNVI_trans hm₀ ((hf a).out m₀ r m' h)

end PNVIInvariant

theorem MemInvariant.toPNVI {α} {x : EvalM α} (h : MemInvariant x) :
    PNVIInvariant x := by
  constructor
  intro m r m' hx
  have hm : m' = m := h.out m r m' hx
  cases hm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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

theorem evalExprPNVI_implicit_pointerToIntegral
    (ctx : Ctx) (sub : LeanModels.C.Expr) (ty : String) (sp : CSpan)
    (structured : Option LeanModels.Clang.QualType)
    (h : Expr.isPure sub = true) :
    PNVIInvariant
      (evalExprPNVI ctx (.implicitCast "PointerToIntegral" sub ty sp structured)) := by
  unfold evalExprPNVI
  refine PNVIInvariant.bind (MemInvariant.toPNVI (evalExpr_memInvariant ctx sub h)) ?_
  intro value
  cases value with
  | ptr p => exact evalPointerToInteger_pnviInvariant p
  | ptrInt _ | funPtr _ | int _ _ | float32 _ | float64 _ | aggregate _ _ | undef =>
      exact PNVIInvariant.refuseUnsupported _

inductive EvalMode where
  | legacy
  | pnvi
deriving Repr, Inhabited, BEq, DecidableEq

def evalExprMode (mode : EvalMode) (ctx : Ctx) (e : LeanModels.C.Expr) : EvalM CVal :=
  match mode with
  | .legacy => evalExpr ctx e
  | .pnvi => evalExprPNVI ctx e

/-! The retained pre-change fragment is deliberately independent. It covers
    the parser's integer-literal case, which is unchanged by C1 v2, and
    refuses every other node until that node's old evaluator arm is retained
    explicitly. -/
def evalExprLegacy (ctx : Ctx) : LeanModels.C.Expr → EvalM CVal
  | .intLit value _ _ structuredType => do
      let t ← intTyOfNode structuredType
      match value.toInt? with
      | some n => pure (.int t n)
      | none => refuseUnsupported s!"integer literal spelling '{value}'"
  | _ => refuseUnsupported "legacy evaluator fragment is not retained"

def legacyConservativityClass (e : LeanModels.C.Expr) : Bool :=
  match e with
  | .intLit .. => true
  | _ => false

theorem evalExpr_legacy_conservative (ctx : Ctx) (e : LeanModels.C.Expr)
    (h : legacyConservativityClass e = true) :
    evalExprLegacy ctx e = evalExpr ctx e := by
  cases e <;> simp [legacyConservativityClass] at h ⊢
  case intLit value ty span structuredType =>
    simp only [evalExprLegacy]
    change (do
      let t ← intTyOfNode structuredType
      match value.toInt? with
      | some n => pure (CVal.int t n)
      | none => refuseUnsupported s!"integer literal spelling '{value}'") = _
    simp only [evalExpr.eq_def]
    rfl

theorem evalExprMode_legacy (ctx : Ctx) (e : LeanModels.C.Expr) :
    evalExprMode .legacy ctx e = evalExpr ctx e := by
  rfl

theorem evalExprMode_legacy_memInvariant (ctx : Ctx) (e : LeanModels.C.Expr)
    (h : Expr.isPure e = true) :
    MemInvariant (evalExprMode .legacy ctx e) := by
  simpa [evalExprMode] using evalExpr_memInvariant ctx e h

/-- Statement-level mode seam. Legacy execution remains the existing recursive
interpreter. PNVI statement recursion is admitted only after every control-flow
edge selects the mode-aware expression entrypoint, so the current boundary is
a loud refusal rather than a partial semantic claim. -/
def execStmtMode (mode : EvalMode) (fuel : Nat) (ctx : Ctx)
    (stmt : LeanModels.C.Stmt) : ExecM Flow :=
  match mode with
  | .legacy => execStmt fuel ctx stmt
  | .pnvi => refuseUnsupported "PNVI statement execution is not integrated"

theorem execStmtMode_legacy (fuel : Nat) (ctx : Ctx) (stmt : LeanModels.C.Stmt) :
    execStmtMode .legacy fuel ctx stmt = execStmt fuel ctx stmt := by
  rfl

def execExprStmtMode (mode : EvalMode) (ctx : Ctx)
    (e : LeanModels.C.Expr) : ExecM Flow := do
  let _ ← evalExprMode mode ctx e
  pure .normal

theorem execExprStmtMode_legacy (ctx : Ctx) (e : LeanModels.C.Expr) :
    execExprStmtMode .legacy ctx e = (do
      let _ ← evalE ctx e
      pure .normal) := by
  rfl

def execReturnMode (mode : EvalMode) (ctx : Ctx)
    (e : Option LeanModels.C.Expr) : ExecM Flow :=
  match e with
  | none => pure (.ret none)
  | some expression => do
      let value ← evalExprMode mode ctx expression
      pure (.ret (some value))

theorem execReturnMode_legacy (ctx : Ctx) (e : Option LeanModels.C.Expr) :
    execReturnMode .legacy ctx e =
      (match e with
      | none => pure (.ret none)
      | some expression => (do
          let value ← evalE ctx expression
          pure (.ret (some value)))) := by
  cases e <;> rfl

def evalCondMode (mode : EvalMode) (ctx : Ctx)
    (e : LeanModels.C.Expr) : ExecM Bool := do
  let value ← evalExprMode mode ctx e
  truthy value

theorem evalCondMode_legacy (ctx : Ctx) (e : LeanModels.C.Expr) :
    evalCondMode .legacy ctx e = evalCond ctx e := by
  rfl

def execIfMode (mode : EvalMode) (fuel : Nat) (ctx : Ctx)
    (condition : LeanModels.C.Expr) (thenBranch elseBranch : LeanModels.C.Stmt) :
    ExecM Flow := do
  if (← evalCondMode mode ctx condition) then
    execStmtMode mode fuel ctx thenBranch
  else
    execStmtMode mode fuel ctx elseBranch

theorem execIfMode_legacy (fuel : Nat) (ctx : Ctx)
    (condition : LeanModels.C.Expr) (thenBranch elseBranch : LeanModels.C.Stmt) :
    execIfMode .legacy fuel ctx condition thenBranch elseBranch =
      (do
        if (← evalCond ctx condition) then
          execStmt fuel ctx thenBranch
        else
          execStmt fuel ctx elseBranch) := by
  rfl

def execLoopConditionMode (mode : EvalMode) (ctx : Ctx)
    (condition : Option LeanModels.C.Expr) : ExecM Bool :=
  match condition with
  | none => pure true
  | some expression => evalCondMode mode ctx expression

theorem execLoopConditionMode_legacy (ctx : Ctx)
    (condition : Option LeanModels.C.Expr) :
    execLoopConditionMode .legacy ctx condition =
      match condition with
      | none => pure true
      | some expression => evalCond ctx expression := by
  cases condition <;> rfl

def pnviChangedExpr_decidable (e : LeanModels.C.Expr) : Decidable (pnviChangedExpr e = true) :=
  inferInstance

def pnviChangedStmt_decidable (s : LeanModels.C.Stmt) : Decidable (pnviChangedStmt s = true) :=
  inferInstance

end LeanModels.C.C23
