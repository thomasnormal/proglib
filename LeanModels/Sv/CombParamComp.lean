import Lean
import LeanModels.Sv.CombGenGuard

/-!
# The parameter stage, node by node

At a symbolic parameter the tactics show the instantiation's environment (`PDesign.paramEnv2`) to agree with the
summary's valuation. The general route (`closeParamEnv`, CombViewTactic.lean) evaluates the whole stage symbolically and
rewrites the goal at every value it cannot compute: one decision of a `?:`, one wrapped intermediate value at a time, each
step rewriting the whole goal. For a localparam that is a sum of many `?:` (the Dadda record's stage count, 51 of them)
that is quadratic in the expression and ran out of every budget.

Here the localparams of a design are evaluated NODE BY NODE instead: for each node of an `int` localparam's initializer a
lemma states the instantiation's value of the node from the values of its operands (`evalAt` at the signed 32-bit type,
IEEE 1800-2023 §11.8.2, and the exact evaluator `evalIntExactRec` of an `int` target), each with the fact that the
node's value is a 32-bit value; the tactic (`closeParamEnvComp`) composes them bottom-up, sharing every sub-result, so the
cost is linear in the size of the expression. A 32-bit fact comes from numeric bounds of the node (`Bnd`), composed by
interval arithmetic from the operands' bounds (a parameter's bounds are shown by `omega` from the hypotheses in context).

The fragment: integer literals, parameters and earlier localparams bound as 32-bit `int`s (`IntB`), `+`, `-`, `*`
(the summary's `CE` admits a product only with a literal factor), `?:` whose condition is a comparison
`s< s<= s> s>= == !=` of two such expressions or such an expression itself. Everything else goes through the general
route. Each lemma is proved against `ctype`, `evalAt` and `evalIntExactRec` themselves; nothing about the instantiation is
assumed. Every arm of a `?:` is owed in the 32-bit range (the instantiation evaluates only the chosen one: a sufficient
condition, never an approximation of the value).

The values the lemmas produce are the summary's own terms (`CE.eval`'s unfolding, as `ceTerm` writes them), so the
agreement `hag` of each localparam is closed by the definitional check alone.
-/

namespace LeanModels.Sv
namespace CombView

/-- A value of the signed 32-bit range. -/
abbrev InR32 (v : Int) : Prop := -2147483648 ≤ v ∧ v < 2147483648

/-- `n` is bound in `env` as a 32-bit signed `int` of value `v`: in `vals` (a loop binding, or an `int` parameter outside
the exact mode), or in `nvals` at `(32, signed)` and not stale (how `paramEnv2` binds an `int` parameter or localparam). -/
def IntB (env : IEnv) (n : String) (v : Int) : Prop :=
  env.vals.lookup n = some v ∨ (env.vals.lookup n = none ∧ env.nvals.lookup n = some (v, 32, true) ∧ n ∉ env.stale)

theorem IntB.intVal {env : IEnv} {n : String} {v : Int} (h : IntB env n v) : env.intVal? n = some v := by
  rcases h with h | ⟨hv, hn, hs⟩
  · simp [IEnv.intVal?, h]
  · simp [IEnv.intVal?, hv, hn, hs]

/-- `IntB` from the environment's own lookups (the tactic shows them by `rfl` on the concrete environment) and an equation
of the bound value (a parameter's `canonInt 32 true x` is `x` in range). -/
theorem IntB.of_nvals (env : IEnv) (n : String) (x v : Int) (hv : env.vals.lookup n = none)
    (hn : env.nvals.lookup n = some (x, 32, true)) (hs : env.stale = []) (hx : x = v) : IntB env n v := by
  subst hx
  refine Or.inr ⟨hv, hn, ?_⟩
  rw [hs]
  simp

/-! ## The lemmas of the nodes -/

/-- The value of an `int` expression at the signed 32-bit type (`evalAt`), its type that type, and the expression of the
INT class (`isIntExact`, `isInt`). -/
def EA (env : IEnv) (e : PExpr) (v : Int) : Prop :=
  ctype env e = .ok (32, true) ∧ evalAt env (32, true) e = .ok v ∧ e.isIntExact env = true ∧ e.isInt env = true

/-- The value of the condition of a `?:` at its own type (a comparison at its 1-bit unsigned type, IEEE 1800-2023
§11.4.4; an `int` at the signed 32-bit type). -/
def EC (env : IEnv) (e : PExpr) (v : Int) : Prop :=
  ∃ ty, ctype env e = .ok ty ∧ evalAt env ty e = .ok v

/-- The value of an `int` expression in the exact evaluator of an `int` target (`evalIntExactRec`). -/
def EI (env : IEnv) (e : PExpr) (v : Int) : Prop :=
  e.isIntExact env = true ∧ e.isInt env = true ∧ evalIntExactRec env e = .ok v

def EU (env : IEnv) (e : PExpr) (v : Int) : Prop :=
  e.isInt env = true ∧ evalInt env e = .ok v

private theorem max32 : max (32 : Nat) 32 = 32 := rfl

theorem cc1_one : convertConst 1 1 false 1 = 1 := by decide
theorem cc1_zero : convertConst 1 1 false 0 = 0 := by decide

theorem EA.int (env : IEnv) (v : Int) (h : InR32 v) : EA env (.int v) v := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  simp only [evalAt, convertConst32 h]

theorem EA.ref (env : IEnv) (n : String) (v : Int) (hb : IntB env n v) (h : InR32 v) :
    EA env (.paramRef n none) v := by
  rcases hb with hv | ⟨hv, hn, -⟩
  · exact ⟨by simp [ctype, hv], by simp [evalAt, hv, convertConst32 h], by simp [PExpr.isIntExact, hv],
      by simp [PExpr.isInt, hv]⟩
  · exact ⟨by simp [ctype, hv, hn], by simp [evalAt, hv, hn, convertConst32 h], by simp [PExpr.isIntExact, hv, hn],
      by simp [PExpr.isInt, hv, hn]⟩

/-- `+` of two `int`s (IEEE 1800-2023 §11.4.3): the sum, wrapped to 32 bits (`constArith`), is the sum in range. -/
theorem EA.add (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) (h : InR32 (a + b)) :
    EA env (.binary (.m0 .add) l r) (a + b) := by
  obtain ⟨hcl, hel, hil, hnl⟩ := hl
  obtain ⟨hcr, her, hir, hnr⟩ := hr
  refine ⟨by simp only [ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]; rfl, ?_,
    by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr]⟩
  simp only [evalAt, SymBinOp.constClass, hel, her, Gen2.except_ok_bind]
  unfold_param_private
  rw [canonInt32_id h]

theorem EA.sub (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) (h : InR32 (a - b)) :
    EA env (.binary (.m0 .sub) l r) (a - b) := by
  obtain ⟨hcl, hel, hil, hnl⟩ := hl
  obtain ⟨hcr, her, hir, hnr⟩ := hr
  refine ⟨by simp only [ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]; rfl, ?_,
    by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr]⟩
  simp only [evalAt, SymBinOp.constClass, hel, her, Gen2.except_ok_bind]
  unfold_param_private
  rw [canonInt32_id h]

/-- `*` of two `int`s, the envelope's `.m0 .mul` spelling. -/
theorem EA.mul0 (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) (h : InR32 (a * b)) :
    EA env (.binary (.m0 .mul) l r) (a * b) := by
  obtain ⟨hcl, hel, hil, hnl⟩ := hl
  obtain ⟨hcr, her, hir, hnr⟩ := hr
  refine ⟨by simp only [ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]; rfl, ?_,
    by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr]⟩
  simp only [evalAt, SymBinOp.constClass, hel, her, Gen2.except_ok_bind]
  unfold_param_private
  rw [canonInt32_id h]

/-- `*` of two `int`s, the envelope's `.mul` spelling. -/
theorem EA.mul (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) (h : InR32 (a * b)) :
    EA env (.binary .mul l r) (a * b) := by
  obtain ⟨hcl, hel, hil, hnl⟩ := hl
  obtain ⟨hcr, her, hir, hnr⟩ := hr
  refine ⟨by simp only [ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]; rfl, ?_,
    by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr]⟩
  simp only [evalAt, SymBinOp.constClass, hel, her, Gen2.except_ok_bind]
  unfold_param_private
  rw [canonInt32_id h]

/-- `**` of two `int`s.  The exponent is self-determined and must be
non-negative.  `evalAt` additionally applies its constant-tier 4096 cap
(IEEE 1800-2023 §11.4.3). -/
theorem EA.pow (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b)
    (hb : 0 ≤ b) (hcap : b ≤ 4096) (h : InR32 (a ^ b.toNat)) :
    EA env (.binary .pow l r) (a ^ b.toNat) := by
  obtain ⟨hcl, hel, hil, hnl⟩ := hl
  obtain ⟨hcr, her, hir, hnr⟩ := hr
  refine ⟨by simp only [ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind], ?_,
    by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr]⟩
  simp only [evalAt, hcl, hel, hcr, her, Gen2.except_ok_bind]
  unfold_param_private
  have hb' : ¬ b < 0 := by omega
  have hc' : ¬ 4096 < b := by omega
  simp [SymBinOp.constClass, hb', hc', canonInt32_id h]

/-- `/` of two `int`s (IEEE 1800-2023 §11.4.2), with a nonzero divisor and
the result represented in the signed 32-bit range. -/
theorem EA.div (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b)
    (hb : b ≠ 0) (h : InR32 (a.tdiv b)) :
    EA env (.binary .div l r) (a.tdiv b) := by
  obtain ⟨hcl, hel, hil, hnl⟩ := hl
  obtain ⟨hcr, her, hir, hnr⟩ := hr
  refine ⟨by simp only [ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]; rfl, ?_,
    by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr]⟩
  simp only [evalAt, SymBinOp.constClass, hel, her, Gen2.except_ok_bind]
  unfold_param_private
  have hb' : (b == 0) = false := beq_false_of_ne hb
  simp [hb', canonInt32_id h]

/-- `$clog2` of a non-negative 32-bit `int` expression.  The argument is read at its
32-bit self-determined type, so the evaluator's `Int.emod` is the same value when
the bounds keep it in `[0,2^32)` (IEEE 1800-2023 §20.8.1). -/
theorem EA.clog2 (env : IEnv) (e : PExpr) (a : Int) (he : EA env e a)
    (h0 : 0 ≤ a) (h1 : a < 4294967296) (h : InR32 (LeanModels.Sv.clog2 a.toNat)) :
    EA env (.sysCall .clog2 e) (LeanModels.Sv.clog2 a.toNat) := by
  obtain ⟨hct, hea, hi, hn⟩ := he
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ctype]
  · simp only [evalAt, hct, hea, Gen2.except_ok_bind]
    unfold_param_private
    rw [show (2 : Int) ^ (32:Nat) = 4294967296 by decide]
    have hem : a.emod 4294967296 = a := Int.emod_eq_of_lt h0 h1
    rw [hem]
    simp [LeanModels.Sv.CombView.convertConst32 h]
  · simp [PExpr.isIntExact]
  · simp [PExpr.isInt]

/-- `c ? t : e` of two `int` arms (IEEE 1800-2023 §11.4.11): the condition at its own type, then only the arm it selects,
at the 32-bit type (`evalAt`). The value is the summary's `CE.eval` of a `cond`. -/
theorem EA.tern (env : IEnv) (c t e : PExpr) (x a b : Int) (hc : EC env c x) (ht : EA env t a) (he : EA env e b) :
    EA env (.ternary c t e) (if x = 0 then b else a) := by
  obtain ⟨ty, hcc, hec⟩ := hc
  obtain ⟨hct, het, hit, hnt⟩ := ht
  obtain ⟨hce, hee, hie, hne⟩ := he
  refine ⟨by simp only [ctype, hct, hce, Gen2.except_ok_bind]; rfl, ?_, by simp [PExpr.isIntExact, hit, hie],
    by simp [PExpr.isInt, hnt, hne]⟩
  simp only [evalAt, hcc, hec, Gen2.except_ok_bind]
  by_cases hx : x = 0
  · simp [hx, hee]
  · simp [hx, het, bne_iff_ne]

theorem EC.ofEA {env : IEnv} {e : PExpr} {v : Int} (h : EA env e v) : EC env e v := ⟨(32, true), h.1, h.2.1⟩

/-! A comparison of two `int`s (IEEE 1800-2023 §11.4.4, §11.4.5): both operands at their common type, the signed 32-bit
one (§11.8.1), the result 1 or 0 at the comparison's 1-bit unsigned type. The values are the summary's `CE.eval` of a
`cmp` (`s>` is `b < a`, `!=` is `if a = b then 0 else 1`). -/

theorem EC.slt (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) :
    EC env (.binary .slt l r) (if a < b then 1 else 0) := by
  obtain ⟨hcl, hel, -, -⟩ := hl
  obtain ⟨hcr, her, -, -⟩ := hr
  refine ⟨(1, false), by simp only [ctype, SymBinOp.constClass], ?_⟩
  simp only [evalAt, ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]
  unfold_param_private
  by_cases hh : a < b <;> simp [hh, hel, her, max32, Gen2.except_ok_bind, cc1_one, cc1_zero]

theorem EC.sle (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) :
    EC env (.binary .sle l r) (if a ≤ b then 1 else 0) := by
  obtain ⟨hcl, hel, -, -⟩ := hl
  obtain ⟨hcr, her, -, -⟩ := hr
  refine ⟨(1, false), by simp only [ctype, SymBinOp.constClass], ?_⟩
  simp only [evalAt, ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]
  unfold_param_private
  by_cases hh : a ≤ b <;> simp [hh, hel, her, max32, Gen2.except_ok_bind, cc1_one, cc1_zero]

theorem EC.sgt (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) :
    EC env (.binary .sgt l r) (if b < a then 1 else 0) := by
  obtain ⟨hcl, hel, -, -⟩ := hl
  obtain ⟨hcr, her, -, -⟩ := hr
  refine ⟨(1, false), by simp only [ctype, SymBinOp.constClass], ?_⟩
  simp only [evalAt, ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]
  unfold_param_private
  by_cases hh : b < a <;> simp [hh, hel, her, max32, Gen2.except_ok_bind, cc1_one, cc1_zero]

theorem EC.sge (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) :
    EC env (.binary .sge l r) (if b ≤ a then 1 else 0) := by
  obtain ⟨hcl, hel, -, -⟩ := hl
  obtain ⟨hcr, her, -, -⟩ := hr
  refine ⟨(1, false), by simp only [ctype, SymBinOp.constClass], ?_⟩
  simp only [evalAt, ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]
  unfold_param_private
  by_cases hh : b ≤ a <;> simp [hh, hel, her, max32, Gen2.except_ok_bind, cc1_one, cc1_zero]

theorem EC.eq (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) :
    EC env (.binary (.m0 .eq) l r) (if a = b then 1 else 0) := by
  obtain ⟨hcl, hel, -, -⟩ := hl
  obtain ⟨hcr, her, -, -⟩ := hr
  refine ⟨(1, false), by simp only [ctype, SymBinOp.constClass], ?_⟩
  simp only [evalAt, ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]
  unfold_param_private
  by_cases hh : a = b <;> simp [hh, hel, her, max32, Gen2.except_ok_bind, cc1_one, cc1_zero]

theorem EC.ne (env : IEnv) (l r : PExpr) (a b : Int) (hl : EA env l a) (hr : EA env r b) :
    EC env (.binary (.m0 .ne) l r) (if a = b then 0 else 1) := by
  obtain ⟨hcl, hel, -, -⟩ := hl
  obtain ⟨hcr, her, -, -⟩ := hr
  refine ⟨(1, false), by simp only [ctype, SymBinOp.constClass], ?_⟩
  simp only [evalAt, ctype, SymBinOp.constClass, hcl, hcr, Gen2.except_ok_bind]
  unfold_param_private
  by_cases hh : a = b <;> simp [hh, hel, her, max32, Gen2.except_ok_bind, cc1_one, cc1_zero]

/-! The exact evaluator of an `int` target (`evalIntExactRec`): every node wrapped to 32 bits, a `?:` through the
width-exact evaluator (`evalSized`, the `evalAt` above). -/

theorem EI.int (env : IEnv) (v : Int) (h : InR32 v) : EI env (.int v) v :=
  ⟨rfl, rfl, by simp only [evalIntExactRec, canonInt32_id h]⟩

theorem EI.ref (env : IEnv) (n : String) (v : Int) (hb : IntB env n v) (h : InR32 v) :
    EI env (.paramRef n none) v := by
  obtain ⟨-, -, hix, hin⟩ := EA.ref env n v hb h
  have he := IEnv.exactIntVal?_of_intVal hb.intVal
  exact ⟨hix, hin, by simp only [evalIntExactRec, he, canonInt32_id h]⟩

theorem EI.add (env : IEnv) (l r : PExpr) (a b : Int) (hl : EI env l a) (hr : EI env r b) (h : InR32 (a + b)) :
    EI env (.binary (.m0 .add) l r) (a + b) := by
  obtain ⟨hil, hnl, hel⟩ := hl
  obtain ⟨hir, hnr, her⟩ := hr
  refine ⟨by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr], ?_⟩
  simp only [evalIntExactRec, hil, hir, hel, her, SymBinOp.intArith, Bool.and_self, ↓reduceIte, Gen2.except_ok_bind,
    canonInt32_id h]

theorem EI.sub (env : IEnv) (l r : PExpr) (a b : Int) (hl : EI env l a) (hr : EI env r b) (h : InR32 (a - b)) :
    EI env (.binary (.m0 .sub) l r) (a - b) := by
  obtain ⟨hil, hnl, hel⟩ := hl
  obtain ⟨hir, hnr, her⟩ := hr
  refine ⟨by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr], ?_⟩
  simp only [evalIntExactRec, hil, hir, hel, her, SymBinOp.intArith, Bool.and_self, ↓reduceIte, Gen2.except_ok_bind,
    canonInt32_id h]

theorem EI.mul0 (env : IEnv) (l r : PExpr) (a b : Int) (hl : EI env l a) (hr : EI env r b) (h : InR32 (a * b)) :
    EI env (.binary (.m0 .mul) l r) (a * b) := by
  obtain ⟨hil, hnl, hel⟩ := hl
  obtain ⟨hir, hnr, her⟩ := hr
  refine ⟨by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr], ?_⟩
  simp only [evalIntExactRec, hil, hir, hel, her, SymBinOp.intArith, Bool.and_self, ↓reduceIte, Gen2.except_ok_bind,
    canonInt32_id h]

theorem EI.mul (env : IEnv) (l r : PExpr) (a b : Int) (hl : EI env l a) (hr : EI env r b) (h : InR32 (a * b)) :
    EI env (.binary .mul l r) (a * b) := by
  obtain ⟨hil, hnl, hel⟩ := hl
  obtain ⟨hir, hnr, her⟩ := hr
  refine ⟨by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr], ?_⟩
  simp only [evalIntExactRec, hil, hir, hel, her, SymBinOp.intArith, Bool.and_self, ↓reduceIte, Gen2.except_ok_bind,
    canonInt32_id h]

/-- The exact `int` evaluator for `**`, with its negative-exponent refusal. -/
theorem EI.pow (env : IEnv) (l r : PExpr) (a b : Int) (hl : EI env l a) (hr : EI env r b)
    (hb : 0 ≤ b) (h : InR32 (a ^ b.toNat)) :
    EI env (.binary .pow l r) (a ^ b.toNat) := by
  obtain ⟨hil, hnl, hel⟩ := hl
  obtain ⟨hir, hnr, her⟩ := hr
  refine ⟨by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr], ?_⟩
  simp only [evalIntExactRec, hil, hir, hel, her, SymBinOp.intArith, Bool.and_self, ↓reduceIte,
    Gen2.except_ok_bind]
  simp [hb, canonInt32_id h]

theorem EI.div (env : IEnv) (l r : PExpr) (a b : Int) (hl : EI env l a) (hr : EI env r b)
    (hb : b ≠ 0) (h : InR32 (a.tdiv b)) :
    EI env (.binary .div l r) (a.tdiv b) := by
  obtain ⟨hil, hnl, hel⟩ := hl
  obtain ⟨hir, hnr, her⟩ := hr
  refine ⟨by simp [PExpr.isIntExact, hil, hir], by simp [PExpr.isInt, hnl, hnr], ?_⟩
  simp only [evalIntExactRec, hil, hir, hel, her, SymBinOp.intArith, Bool.and_self, ↓reduceIte, Gen2.except_ok_bind,
    canonInt32_id h]
  have hb' : (b == 0) = false := beq_false_of_ne hb
  simp [hb']

theorem EI.squash2 (env : IEnv) (w : Nat) (e : PExpr) (v : Int) (h : EA env e v)
    (hv : InR32 v) :
    EI env (.squash2 w e) v := by
  obtain ⟨hct, hev, hix, hin⟩ := h
  refine ⟨by change e.isIntExact env = true; exact hix,
    by change e.isInt env = true; exact hin, ?_⟩
  simp [evalIntExactRec, evalSized, ctype, hct, evalAt, hev, convertConst32 hv,
    PExpr.pushedTarget, Gen2.except_ok_bind]

theorem EU.int (env : IEnv) (v : Int) : EU env (.int v) v := by
  simp [EU, PExpr.isInt, evalInt]

theorem EU.ref (env : IEnv) (n : String) (v : Int) (hb : IntB env n v) :
    EU env (.paramRef n none) v := by
  exact ⟨isInt_paramRef_of_intVal hb.intVal, evalInt_paramRef_of_intVal hb.intVal⟩

theorem EU.div (env : IEnv) (l r : PExpr) (a b : Int) (hl : EU env l a) (hr : EU env r b)
    (hb : b ≠ 0) : EU env (.binary .div l r) (a.tdiv b) := by
  exact ⟨by simp [EU, hl.1, hr.1, SymBinOp.intArith],
    evalInt_div_of hl.1 hr.1 hl.2 hr.2 hb⟩

/-- A `?:` in the exact evaluator: `evalIntExactRec` has no case of its own for it and evaluates it width-exactly
(`evalSized`: its type, then `evalAt` at that type, no assignment target to check). -/
theorem EI.tern (env : IEnv) (c t e : PExpr) (v : Int) (h : EA env (.ternary c t e) v) :
    EI env (.ternary c t e) v := by
  obtain ⟨hc, he, hi, hn⟩ := h
  refine ⟨hi, hn, ?_⟩
  unfold evalIntExactRec
  simp only [evalSized, hc, he, Gen2.except_ok_bind] <;> rfl

/-- The exact `int` evaluator for `$clog2`, reusing the propagated-type result
and the same 32-bit fit. -/
theorem EI.clog2 (env : IEnv) (e : PExpr) (a : Int) (he : EA env e a)
    (h0 : 0 ≤ a) (h1 : a < 4294967296) (h : InR32 (LeanModels.Sv.clog2 a.toNat)) :
    EI env (.sysCall .clog2 e) (LeanModels.Sv.clog2 a.toNat) := by
  obtain ⟨hct, hea, hi, hn⟩ := he
  have hce : ctype env (.sysCall .clog2 e) = .ok (32, true) := by simp [ctype]
  have hev : evalAt env (32, true) (.sysCall .clog2 e) = .ok (LeanModels.Sv.clog2 a.toNat) := by
    exact (EA.clog2 env e a ⟨hct, hea, hi, hn⟩ h0 h1 h).2.1
  refine ⟨by simp [PExpr.isIntExact], by simp [PExpr.isInt], ?_⟩
  simp only [evalIntExactRec, evalSized, hce, PExpr.pushedTarget]
  change (do let v ← evalAt env (32, true) (.sysCall .clog2 e); Except.ok v) = _
  rw [hev]
  rfl

/-! ## A localparam, the localparams, the stage -/

/-- **An `int` localparam binds its value** (`bindLocal`): a localparam of a declared packed type that is the INT class
(`declConstType` none: 32 bits, signed), in the exact mode, whose initializer the exact evaluator gives `v` in range,
is bound in `nvals` at `v`, `(32, signed)`. -/
theorem cf_bindLocal (env : IEnv) (lp : PLocalParam) (ds : List PDim) (rs : Option Nat) (v : Int)
    (hty : lp.type? = some (.packed ds rs)) (hdc : declConstType env (some (.packed ds rs)) lp.signed? = .ok none)
    (hi : env.int32 = true) (h : EI env lp.expr v) (hr : InR32 v) :
    bindLocal env lp = .ok (env.bindNVal lp.name v 32 true) := by
  obtain ⟨hix, hin, hev⟩ := h
  have ht : evalIntTarget env lp.expr = .ok v := by
    simp only [evalIntTarget, hin, hi, ↓reduceIte, evalIntExact, Bool.not_true, Bool.false_eq_true, hev]
  unfold bindLocal
  rw [hty]
  simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, hdc, Gen2.except_ok_bind, ht, hi, ↓reduceIte]
  split
  · rfl
  · rw [canonInt32_id hr]

theorem cf_bindLocalUntypedInt (env : IEnv) (lp : PLocalParam) (v : Int)
    (hty : lp.type? = none) (hs : lp.signed? = none) (hstale : env.stale = [])
    (hwide : lp.expr.hasWideLiteral = false) (hicarus : lp.expr.icarusWidens env = false)
    (h : EU env lp.expr v) :
    bindLocal env lp = .ok (env.bindVal lp.name v) := by
  obtain ⟨hi, hev⟩ := h
  unfold bindLocal
  rw [hty]
  simp [evalUntyped, evalUntypedLegacy, hs, hstale, hwide, hicarus, hi, hev,
    Gen2.except_ok_bind]

/-- A packed non-`int` localparam binds its exact declared value.  The
initializer is evaluated at the declared width, then canonicalized with the
declared signedness (IEEE 1800-2023 §§6.20.2, 10.8). -/
theorem cf_bindLocalTyped (env : IEnv) (lp : PLocalParam) (ds : List PDim) (rs : Option Nat)
    (w : Nat) (s : Bool) (v : Int)
    (hty : lp.type? = some (.packed ds rs))
    (hdc : declConstType env (some (.packed ds rs)) lp.signed? = .ok (some (w, s)))
    (hint : lp.expr.isInt env = false)
    (h : evalAssign env w lp.expr = .ok v) :
    bindLocal env lp = .ok ((env.withPDims lp.name lp.type?).bindNVal lp.name (canonInt w s v) w s) := by
  unfold bindLocal
  rw [hty]
  simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, hdc, Gen2.except_ok_bind]
  rw [h]
  simp [hint]
  rfl

/-! `withPDims` records the declared range in a separate field.  The
`nvals` table is unchanged, even when the range bounds cannot be reduced at
the current symbolic point.  Keeping this projection fact explicit lets the
proof tactic expose a newly bound typed localparam without unfolding the
range evaluator. -/
theorem IEnv.nvals_withPDims (env : IEnv) (n : String) (ty : Option PType) :
    (env.withPDims n ty).nvals = env.nvals := by
  cases ty with
  | none => rfl
  | some ty =>
    cases ty with
    | packed ds rs =>
      by_cases h : ds.all (fun d => d.msb.isLitBound && d.lsb.isLitBound)
      · simp [IEnv.withPDims, h]
      · simp only [IEnv.withPDims, h]
        cases hm : ds.mapM (fun d => do pure ((← evalInt env d.msb), (← evalInt env d.lsb))) with
        | error e => simp
        | ok es => simp
    | typeRef x pkg w => rfl
    | unrecoverable w => rfl

theorem evalAssign_lit (env : IEnv) (w : Nat) (v : LVec) (n : Nat)
    (h : v.toNat? = some n) :
    evalAssign env w (.lit v) = .ok (convertConst v.width (max w v.width) false n) := by
  simp [evalAssign, evalAt, ctype, PExpr.mentionsAny, h]
  rfl

theorem bindLocals_cons_ok {env env' : IEnv} {lp : PLocalParam} {rest : List PLocalParam}
    (h : bindLocal env lp = .ok env') : bindLocals env (lp :: rest) = bindLocals env' rest := by
  simp [bindLocals, bindLocalsLegacy, h]

theorem bindLocals_nil (env : IEnv) : bindLocals env [] = .ok env := rfl

/-- The part of `paramEnv2` after the localparams (verbatim the rest of its `do` block). -/
def paramTail (d : PDesign) (env1 : IEnv) : Res IEnv := do
  let env2 ← bindEnums env1 d.enums
  let pws ← typedParamWidthsE env2
    (d.params.map (fun p => (p.name, p.type?))
      ++ d.localParams.map (fun lp => (lp.name, lp.type?)))
  let env2 := { env2 with pwidths := pws }
  .ok { env2 with dims := dimTableFast env2 d.decls, functions := d.functions }

/-- **`paramEnv2` with the localparams' environment given**: the packages, enums and parameters bound as the stage binds
them, then the localparams (`hL`, shown node by node), then the rest of the stage. -/
theorem paramEnv2_of_locals {d : PDesign} {args : List Int} {envP envE env0 env1 : IEnv}
    (hE : bindPackageEnums { int32 := true, functions := d.functions } d.enums = .ok envE)
    (hP : bindPackageParams envE d.packageParams = .ok envP)
    (hB : bindParamsRes envP d.params args = .ok env0)
    (hL : bindLocals env0 d.localParams d.decls = .ok env1) :
    d.paramEnv2 args = paramTail d env1 := by
  unfold PDesign.paramEnv2 paramTail
  have hL' : bindLocals env0 d.localParams d.decls = .ok env1 := hL
  simp only [hE, hP, hB, hL', Res.ok_bind]

/-! ## Bounds: interval arithmetic on the values -/

/-- `x` lies in `[lo, hi]`. -/
def Bnd (lo hi x : Int) : Prop := lo ≤ x ∧ x ≤ hi

theorem bnd_eq (x lo : Int) (h : x = lo) : Bnd lo lo x := by
  subst h; exact ⟨Int.le_refl _, Int.le_refl _⟩

theorem bnd_add (lo1 hi1 lo2 hi2 lo hi a b : Int) (h1 : Bnd lo1 hi1 a) (h2 : Bnd lo2 hi2 b)
    (hlo : lo1 + lo2 = lo) (hhi : hi1 + hi2 = hi) : Bnd lo hi (a + b) := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  subst hlo hhi
  exact ⟨by omega, by omega⟩

theorem bnd_sub (lo1 hi1 lo2 hi2 lo hi a b : Int) (h1 : Bnd lo1 hi1 a) (h2 : Bnd lo2 hi2 b)
    (hlo : lo1 - hi2 = lo) (hhi : hi1 - lo2 = hi) : Bnd lo hi (a - b) := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  subst hlo hhi
  exact ⟨by omega, by omega⟩

/-- A product with a non-negative literal factor on the left. -/
theorem bnd_mul_l (k lo1 hi1 lo hi b : Int) (hk : 0 ≤ k) (h : Bnd lo1 hi1 b) (hlo : k * lo1 = lo)
    (hhi : k * hi1 = hi) : Bnd lo hi (k * b) := by
  obtain ⟨ha, hb⟩ := h
  subst hlo hhi
  exact ⟨Int.mul_le_mul_of_nonneg_left ha hk, Int.mul_le_mul_of_nonneg_left hb hk⟩

/-- A product with a negative literal factor on the left. -/
theorem bnd_mul_l_neg (k lo1 hi1 lo hi b : Int) (hk : k < 0) (h : Bnd lo1 hi1 b) (hlo : k * hi1 = lo)
    (hhi : k * lo1 = hi) : Bnd lo hi (k * b) := by
  obtain ⟨ha, hb⟩ := h
  subst hlo hhi
  exact ⟨Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hk) hb, Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hk) ha⟩

theorem bnd_mul_r (k lo1 hi1 lo hi b : Int) (hk : 0 ≤ k) (h : Bnd lo1 hi1 b) (hlo : k * lo1 = lo)
    (hhi : k * hi1 = hi) : Bnd lo hi (b * k) := by
  rw [Int.mul_comm]
  exact bnd_mul_l k lo1 hi1 lo hi b hk h hlo hhi

theorem bnd_mul_r_neg (k lo1 hi1 lo hi b : Int) (hk : k < 0) (h : Bnd lo1 hi1 b) (hlo : k * hi1 = lo)
    (hhi : k * lo1 = hi) : Bnd lo hi (b * k) := by
  rw [Int.mul_comm]
  exact bnd_mul_l_neg k lo1 hi1 lo hi b hk h hlo hhi

/-! A positive-divisor quotient stays between the dividend and zero.  This is
the interval fact used for parameter quotients: the exact `int` operation is
truncation toward zero (IEEE 1800-2023 §11.4.2), and the denominator's lower
bound supplies the nonzero proof. -/
theorem bnd_tdiv_pos (lo hi dlo dhi a b : Int) (h1 : Bnd lo hi a) (h2 : Bnd dlo dhi b)
    (hdlo : 0 < dlo) : Bnd (min lo 0) (max hi 0) (a.tdiv b) := by
  obtain ⟨hla, hha⟩ := h1
  obtain ⟨hld, hhd⟩ := h2
  have hb : 0 < b := Int.lt_of_lt_of_le hdlo hld
  by_cases ha : 0 ≤ a
  · have hq0 : 0 ≤ a.tdiv b := Int.tdiv_nonneg ha (Int.le_of_lt hb)
    have hqa : a.tdiv b ≤ a := Int.tdiv_le_self b ha
    constructor
    · simp only [Int.min_def]
      split <;> omega
    · simp only [Int.max_def]
      split <;> omega
  · have hna : 0 ≤ -a := by omega
    have hq0 : 0 ≤ (-a).tdiv b := Int.tdiv_nonneg hna (Int.le_of_lt hb)
    have hqa : (-a).tdiv b ≤ -a := Int.tdiv_le_self b hna
    rw [show a = -(-a) by omega, Int.neg_tdiv]
    constructor
    · simp only [Int.min_def]
      split <;> omega
    · simp only [Int.max_def]
      split <;> omega

theorem bnd_ite (p : Prop) [Decidable p] (lo hi a b : Int) (ha : Bnd lo hi a) (hb : Bnd lo hi b) :
    Bnd lo hi (if p then a else b) := by
  split
  · exact ha
  · exact hb

theorem bnd_widen (lo1 hi1 lo hi x : Int) (h : Bnd lo1 hi1 x) (hlo : lo ≤ lo1) (hhi : hi1 ≤ hi) : Bnd lo hi x := by
  obtain ⟨ha, hb⟩ := h
  exact ⟨Int.le_trans hlo ha, Int.le_trans hb hhi⟩

theorem bnd_of (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) : Bnd lo hi x := ⟨h1, h2⟩

/-- Bounds for a positive literal base raised to a non-negative symbolic exponent.
The exponent is the self-determined `int` value used by `**` (IEEE 1800-2023
§11.4.3), so its interval can be transported through `Int.toNat`. -/
theorem bnd_pow (k lo hi e : Int) (hk : 1 ≤ k) (hb : Bnd lo hi e) (hlo : 0 ≤ lo) :
    Bnd (k ^ lo.toNat) (k ^ hi.toNat) (k ^ e.toNat) := by
  have hkp : 0 < k := by omega
  have he0 : 0 ≤ e := Int.le_trans hlo hb.1
  have hlo' : lo.toNat ≤ e.toNat := Int.toNat_le_toNat hb.1
  have hhi' : e.toNat ≤ hi.toNat := Int.toNat_le_toNat hb.2
  have hloPow : lo.toNat ≤ e.toNat := hlo'
  have hhiPow : e.toNat ≤ hi.toNat := hhi'
  have h1 : (k.toNat : Int) ^ lo.toNat ≤ (k.toNat : Int) ^ e.toNat := by
    rw [← Int.natCast_pow, ← Int.natCast_pow]
    exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hloPow)
  have h2 : (k.toNat : Int) ^ e.toNat ≤ (k.toNat : Int) ^ hi.toNat := by
    rw [← Int.natCast_pow, ← Int.natCast_pow]
    exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hhiPow)
  have hkcast : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  change (k ^ lo.toNat ≤ k ^ e.toNat) ∧ (k ^ e.toNat ≤ k ^ hi.toNat)
  simpa [hkcast] using And.intro h1 h2

theorem bnd_clog2 (x lo hi : Int) (hb : Bnd lo hi x) (hlo : 0 ≤ lo)
    (hhi : hi < 4294967296) : Bnd 0 hi (LeanModels.Sv.clog2 x.toNat) := by
  have hx0 : 0 ≤ x := Int.le_trans hlo hb.1
  have hx1 : x < 4294967296 := Int.lt_of_le_of_lt hb.2 hhi
  have hn : (x.toNat : Int) ≤ hi := by
    rw [Int.toNat_of_nonneg hx0]
    exact hb.2
  have hc := LeanModels.Sv.CombView.clog2_le x.toNat
  have hc' : (LeanModels.Sv.clog2 x.toNat : Int) ≤ (x.toNat : Int) := by exact_mod_cast hc
  constructor <;> omega

/-! A tighter upper bound for `$clog2` follows from the defining power
bound.  This keeps a symbolic `$clog2` result small when its argument has a
finite interval, while retaining the exact argument value in the node. -/
theorem bnd_clog2_of_hi (x lo hi : Int) (hb : Bnd lo hi x) (hlo : 0 ≤ lo) :
    Bnd 0 (LeanModels.Sv.clog2 hi.toNat) (LeanModels.Sv.clog2 x.toNat) := by
  have hx0 : 0 ≤ x := Int.le_trans hlo hb.1
  have hxnat : x.toNat ≤ hi.toNat := Int.toNat_le_toNat hb.2
  have hpow : hi.toNat ≤ 2 ^ LeanModels.Sv.clog2 hi.toNat :=
    LeanModels.Sv.CombView.le_two_pow_clog2 hi.toNat
  have hxp : x.toNat ≤ 2 ^ LeanModels.Sv.clog2 hi.toNat := Nat.le_trans hxnat hpow
  have hc : LeanModels.Sv.clog2 x.toNat ≤ LeanModels.Sv.clog2 hi.toNat := by
    unfold LeanModels.Sv.clog2
    by_cases h1 : x.toNat ≤ 1
    · simp only [h1, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      have h2 : x.toNat - 1 ≠ 0 := by omega
      have hlog : (x.toNat - 1).log2 < LeanModels.Sv.clog2 hi.toNat := by
        apply (Nat.log2_lt h2).2
        omega
      exact Nat.succ_le_of_lt hlog
  constructor
  · exact_mod_cast Nat.zero_le (LeanModels.Sv.clog2 x.toNat)
  · exact_mod_cast hc

theorem inR_of_bnd (lo hi x : Int) (h : Bnd lo hi x) (hlo : -2147483648 ≤ lo) (hhi : hi < 2147483648) : InR32 x := by
  obtain ⟨ha, hb⟩ := h
  exact ⟨Int.le_trans hlo ha, Int.lt_of_le_of_lt hb hhi⟩

/-- A parameter bound as `canonInt 32 true x` (`bindParams` in the exact mode) is `x` where `x` is in range. -/
theorem canon_of_inR (x : Int) (h : InR32 x) : canonInt 32 true x = x := canonInt32_id h

end CombView
end LeanModels.Sv
