import LeanModels.Sv.SeqCycleInstant
import LeanModels.Sv.SeqCycleObl
import LeanModels.Sv.CombViewTactic
import LeanModels.Sv.Loop2Frag
import LeanModels.Sv.Lib.BitVecArith

/-!
# The clocked stages at symbolic parameters (`LeanModels.Sv.Kernel`, plumbing for `SeqCycle`)

The theory (`SeqCycle.lean`) relates the ordinary E route's slot function to a cycle on views. What remains per
design is computation at the design's symbolic parameters, and these macros do it, kernel-checked by `simp` and
`omega` (no `decide` on the loaded design: its instantiation is well-founded recursion, measured):

* `sv_seq_inst [X.e, X.pdesign] at hE` turns `hE : X.e P… = .ok E` into `hE : <normal form> = E`: the route's
  instantiation (`PDesign.instantiateCoreMemFrom`) evaluated at the symbolic parameters through its definitions'
  equation lemmas; the side conditions on the parameters (the 32-bit range of an `int` parameter, a declared width
  `[P-1:0]`, the unsigned range of an `int unsigned` parameter, the condition of a conditional generate construct)
  are closed by `omega` from the hypotheses in context. A generate loop is not expanded (the stage names it).
* `sv_seq_profile` closes `E.SeqProfile clk` on the normal form (`hE` substituted).
* `sv_seq_cycle h : E.cycleV clk v d using hE` (or `E.cycleMV clk (v, mv) d`) adds `h : … = <the computed result>`:
  THE CYCLE EQUATIONS, the pre and post sample of one cycle evaluated from the route's own definitions on a symbolic
  view (and memory view); a condition on the parameters is decided by `omega` from the context. A decision stays an
  `if` on values (an `if`, a `case` arm, an edge that may fire, a run-time index: `seqIndexRead`/`seqIndexWin`); a
  memory's next contents come out as one write equation (`memWrite`) and its reads as one read equation (`memRd`).
  A procedural `for` loop of nonblocking element writes comes out as ONE write equation over the header's value list
  (`memWriteL mv m (intRange a n) key data`: the list a function of the parameters, never unrolled), to be read through
  `memWriteL_id` / `memWriteL_index` / `memWriteL_of_not_key` with the index facts `seqK_index?_ofInt32`.

Each macro takes extra simp lemmas in brackets for facts of the design the default sets do not know. Nothing here is
trusted: every step is a `simp` or `omega` proof the kernel checks.
-/

namespace LeanModels.Sv.Kernel

open LeanModels.Sv

set_option autoImplicit false

/-! ## Lemmas the normalizations use -/

theorem seqE_except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem seqE_except_mapError_ok {ε ε' α : Type} (g : ε → ε') (a : α) :
    (Except.ok a : Except ε α).mapError g = .ok a := rfl

theorem seqE_except_pure {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

/-- The declared width of `[P-1:0]` at a parameter `P ≥ 1`. -/
theorem seqE_natAbs_sub_one_add_one (N : Nat) (h : 1 ≤ N) : ((N : Int) - 1).natAbs + 1 = N := by omega

theorem seqE_natAbs_sub_one (N : Nat) (h : 1 ≤ N) : ((N : Int) - 1).natAbs = N - 1 := by omega

/-- The declared width of `[A+B-1:0]` at parameters with `A + B ≥ 1`. -/
theorem seqE_natAbs_add_sub_one_add_one (A B : Nat) (h : 1 ≤ A + B) :
    ((A : Int) + (B : Int) - 1).natAbs + 1 = A + B := by
  omega

/-! `declConstType` first computes a packed type's width and only then applies
the declared signedness rule.  Keeping that sequencing as a named equation
lets callers normalize a parameter-dependent packed type without unfolding
the whole parameter-binding route. -/
theorem seqE_declConstType_packed_of_width (env : IEnv) (ds : List PDim) (r : Option Nat)
    (w : Nat) (s : Bool) (h : (PType.packed ds r).width env = .ok w) :
    declConstType env (some (PType.packed ds r)) (some s) =
      .ok (if w == 32 && s then none else some (w, s)) := by
  simp only [declConstType]
  rw [h]
  rfl

/-- No positive edge into a 0. -/
theorem seqE_isPosedge_l0 (b : Logic) : isPosedge b .l0 = false := by cases b <;> rfl

/-- Bit 0 as the cycle stage leaves it for a vector of known nonzero width (`v.bits[0]`), as the edge table reads it. -/
theorem seqE_getElem_zero (v : LVec) (h : 0 < v.bits.size) : v.bits[0]'h = v.bits[0]?.getD .lx := by
  simp [Array.getElem?_eq_getElem h]

theorem seqE_bit0_zero : (LVec.ofBitVec 0#1).bits[0]? = some Logic.l0 := by decide
theorem seqE_bit0_one : (LVec.ofBitVec 1#1).bits[0]? = some Logic.l1 := by decide

theorem seqE_resizeU_resizeU (v : LVec) (w : Nat) : (v.resizeU w).resizeU w = v.resizeU w :=
  LVec.resizeU_of_width (LVec.width_resizeU v w)

theorem seqE_resizeU_l0 : (⟨#[.l0]⟩ : LVec).resizeU 1 = ⟨#[.l0]⟩ := by decide

theorem seqE_width_bit (b : Logic) : (⟨#[b]⟩ : LVec).width = 1 := rfl

/-- Vector `+` has the wider operand's width. -/
theorem seqE_width_add (a b : LVec) : (a.add b).width = max a.width b.width := by
  unfold LVec.add
  split
  · exact LVec.width_ofNat _ _
  · simp [LVec.arithWidth]

/-- A whole-signal write at offset 0 of a value of the signal's width is that value. -/
theorem seqE_insertAt_zero {v p : LVec} (h : p.width = v.width) : v.insertAt 0 p = p :=
  LVec.insertAt_zero_of_width_eq h
theorem seqE_resizeU_l1 : (⟨#[.l1]⟩ : LVec).resizeU 1 = ⟨#[.l1]⟩ := by decide

/-- `{n{b}}` of one bit is `n` copies of the bit (§11.4.12.1): the replication of a one-bit literal, as a reset value
`{N{1'b0}}` writes it, in the form the knownness lemmas read (`LVec.replicate_l0`, `LVec.replicate_l1`). -/
theorem seqE_replVec_bit (n : Nat) (b : Logic) : LVec.replVec n ⟨#[b]⟩ = LVec.replicate n b := by
  have h : ∀ k : Nat, (List.replicate k [b]).flatten = List.replicate k b := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  unfold LVec.replVec LVec.replicate
  congr 1
  apply Array.ext'
  rw [Array.toList_flatten, Array.toList_replicate, List.map_replicate, Array.toList_replicate]
  exact h n

/-! ## Constant expressions over a parameter of an unsigned type

A dimension `[W-1:0]` over `parameter int W` is INT-class and the instantiation evaluates it in 32-bit signed arithmetic
(`evalIntExact`). Over `parameter int unsigned W` it is not: the instantiation sizes the expression (§11.6:
`evalSized`, the propagated type `ctype`, the evaluation at that type `evalAt`) and wraps every value to the unsigned
32-bit type. The instantiation pass evaluates that route through the lemmas below (a parameter read, an integer
literal, `+`, `-`, `*`; any other operator stays as the route left it and the stage reports the design as not
instantiated), and the arithmetic pass reads a wrapped value as itself where `omega` places it in `[0, 2^32)` from the
hypotheses in context. -/

/-- An unsigned 32-bit wrap of a value in `[0, 2^32)` is the value. -/
theorem seqE_canonU32_of_bounds {v : Int} (h1 : 0 ≤ v) (h2 : v < 4294967296) : canonInt 32 false v = v := by
  have h : (2 : Int) ^ 32 = 4294967296 := by decide
  unfold canonInt
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [h]
  exact Int.emod_eq_of_lt h1 h2

/-- The conversion of a 32-bit value in `[0, 2^32)` to the unsigned 32-bit type is the value. -/
theorem seqE_convertU32_of_bounds {v : Int} (h1 : 0 ≤ v) (h2 : v < 4294967296) :
    convertConst 32 32 false v = v := by
  have h : (2 : Int) ^ 32 = 4294967296 := by decide
  unfold convertConst
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h]
  have e : v.emod 4294967296 = v := Int.emod_eq_of_lt h1 h2
  rw [e]
  exact seqE_canonU32_of_bounds h1 h2

/-- `evalAt` on an integer literal. -/
theorem seqE_evalAt_int (env : IEnv) (ty : Nat × Bool) (v : Int) :
    evalAt env ty (.int v) = .ok (convertConst 32 ty.1 ty.2 v) := by
  simp only [evalAt]

/-- `evalAt` on a parameter read. -/
theorem seqE_evalAt_param (env : IEnv) (ty : Nat × Bool) (n : String) :
    evalAt env ty (.paramRef n none) = (match env.vals.lookup n with
      | some v => .ok (convertConst 32 ty.1 ty.2 v)
      | none =>
          match env.nvals.lookup n with
          | some (v, w, _) => .ok (convertConst w ty.1 ty.2 v)
          | none => .error s!"unbound parameter '{n}'") := by
  simp only [evalAt]
  cases h1 : List.lookup n env.vals with
  | some v => rfl
  | none =>
      cases h2 : List.lookup n env.nvals with
      | none => rfl
      | some t => rfl

/-- `evalAt` on a difference: both operands at the propagated type, the result wrapped to it. -/
theorem seqE_evalAt_sub (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .sub) l r) = (do
      let a ← evalAt env ty l
      let b ← evalAt env ty r
      .ok (canonInt ty.1 ty.2 (a - b))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

/-- `evalAt` on a sum. -/
theorem seqE_evalAt_add (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .add) l r) = (do
      let a ← evalAt env ty l
      let b ← evalAt env ty r
      .ok (canonInt ty.1 ty.2 (a + b))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

/-- `evalAt` on a product. -/
theorem seqE_evalAt_mul (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .mul) l r) = (do
      let a ← evalAt env ty l
      let b ← evalAt env ty r
      .ok (canonInt ty.1 ty.2 (a * b))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

/-! `$clog2` is evaluated at the argument's propagated type and then converted to the
result type (IEEE 1800-2023 §20.8.1).  The residue is explicit because `evalAt`
reads an unsigned argument through its width before applying the ceiling logarithm. -/

/-- `evalAt` on `$clog2 (e)`. -/
theorem seqE_evalAt_clog2 (env : IEnv) (ty : Nat × Bool) (e : PExpr) :
    evalAt env ty (.sysCall .clog2 e) = (do
      let ety ← ctype env e
      let v ← evalAt env ety e
      .ok (convertConst 32 ty.1 ty.2 (clog2 (v.emod ((2 : Int) ^ ety.1)).toNat : Int))) := by
  simp only [evalAt]

/-- A nonnegative integer below `2^32` is its own 32-bit residue. -/
theorem seqE_emod_32 {v : Int} (h1 : 0 ≤ v) (h2 : v < 4294967296) :
    v.emod ((2 : Int) ^ 32) = v := by
  have h : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [h]
  exact Int.emod_eq_of_lt h1 h2

/-- `$clog2 n ≥ 1` for `n ≥ 2`. -/
theorem seqE_clog2_pos {n : Nat} (h : 2 ≤ n) : 1 ≤ clog2 n := by
  unfold clog2
  split <;> omega

/-- `$clog2 (2^k) = k`. -/
theorem seqE_clog2_two_pow (k : Nat) : clog2 (2 ^ k) = k := by
  unfold clog2
  split
  · rename_i h
    cases k with
    | zero => rfl
    | succ k =>
        have hpow : 2 ≤ 2 ^ (k + 1) := by
          have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ k + 1 by omega)
          simpa using this
        omega
  · rename_i h
    cases k with
    | zero => simp at h
    | succ k =>
        rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hlog : (2 ^ k * 2 - 1).log2 = k := by
          rw [Nat.log2_eq_iff (by omega)]
          constructor
          · omega
          · rw [Nat.pow_succ]
            omega
        omega

/-- `$clog2 (2^k + 1) = k + 1`. -/
theorem seqE_clog2_two_pow_succ (k : Nat) : clog2 (2 ^ k + 1) = k + 1 := by
  unfold clog2
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  split
  · omega
  · have hlog : (2 ^ k + 1 - 1).log2 = k := by
      rw [Nat.add_sub_cancel, Nat.log2_two_pow]
    omega

/-- The packed width `[clog2 N - 1:0]` after the route's unsigned read. -/
theorem seqE_wclog (N : Nat) (h : 1 ≤ clog2 N) :
    (((clog2 (if (N : Int) < 0 then (N : Int).emod 4294967296 else (N : Int)).toNat : Nat) : Int) - 1).natAbs + 1 =
      clog2 N := by
  have hn : ¬ ((N : Int) < 0) := by omega
  simp only [hn, if_false, Int.toNat_natCast]
  omega

/-- The packed width `[clog2 (N + 1) - 1:0]` after the route's unsigned read. -/
theorem seqE_wclog1 (N : Nat) (h : 1 ≤ clog2 (N + 1)) :
    (((clog2 (if (N : Int) + 1 < 0 then ((N : Int) + 1).emod 4294967296 else (N : Int) + 1).toNat : Nat) : Int) - 1).natAbs + 1 =
      clog2 (N + 1) := by
  have hn : ¬ ((N : Int) + 1 < 0) := by omega
  simp only [hn, if_false]
  have ht : ((N : Int) + 1).toNat = N + 1 := by omega
  rw [ht]
  omega

/-! ## The condition of a conditional generate construct

The route selects the arm of `if (c) … else …` by `evalGenGuard` (the condition typed by `ctype` and evaluated at its
type by `evalAt`, IEEE 1800-2017 §27.5, §11.6). The instantiation pass evaluates a comparison of two constant
operands through the lemmas below (each is `evalAt`'s own arm for that operator: the operands at their common type, the
frontend's signedness check kept, the 0/1 result converted to the condition's type); the arithmetic pass then decides
the comparison by `omega` from the hypotheses in context, so a structure theorem states the arm it is about as a
hypothesis on the parameters (`(h : REG = 0)`, `(h : 1 ≤ REG)`). A condition the hypotheses do not decide stays an
`if`, and the stage reports the design as not instantiated at these parameters. -/

/-- `evalAt` on `l == r`. -/
theorem seqE_evalAt_eq (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .eq) l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      let a ← evalAt env (max wl wr, sl && sr) l
      let b ← evalAt env (max wl wr, sl && sr) r
      .ok (convertConst 1 ty.1 ty.2 (if a == b then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

/-- `evalAt` on `l != r`. -/
theorem seqE_evalAt_ne (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .ne) l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      let a ← evalAt env (max wl wr, sl && sr) l
      let b ← evalAt env (max wl wr, sl && sr) r
      .ok (convertConst 1 ty.1 ty.2 (if a != b then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_slt (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary .slt l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (true && !(sl && sr) || false && (sl && sr)) = true then
        .error s!"'{(SymBinOp.slt).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a < b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_sle (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary .sle l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (true && !(sl && sr) || false && (sl && sr)) = true then
        .error s!"'{(SymBinOp.sle).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a ≤ b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_sgt (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary .sgt l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (true && !(sl && sr) || false && (sl && sr)) = true then
        .error s!"'{(SymBinOp.sgt).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a > b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_sge (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary .sge l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (true && !(sl && sr) || false && (sl && sr)) = true then
        .error s!"'{(SymBinOp.sge).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a ≥ b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_lt (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .lt) l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (false && !(sl && sr) || true && (sl && sr)) = true then
        .error s!"'{((SymBinOp.m0 .lt)).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a < b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_le (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .le) l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (false && !(sl && sr) || true && (sl && sr)) = true then
        .error s!"'{((SymBinOp.m0 .le)).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a ≤ b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_gt (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .gt) l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (false && !(sl && sr) || true && (sl && sr)) = true then
        .error s!"'{((SymBinOp.m0 .gt)).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a > b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

theorem seqE_evalAt_ge (env : IEnv) (ty : Nat × Bool) (l r : PExpr) :
    evalAt env ty (.binary (.m0 .ge) l r) = (do
      let (wl, sl) ← ctype env l
      let (wr, sr) ← ctype env r
      if (false && !(sl && sr) || true && (sl && sr)) = true then
        .error s!"'{((SymBinOp.m0 .ge)).sym}' contradicts the operand signedness (constant tier)"
      else do
        let a ← evalAt env (max wl wr, sl && sr) l
        let b ← evalAt env (max wl wr, sl && sr) r
        .ok (convertConst 1 ty.1 ty.2 (if decide (a ≥ b) = true then 1 else 0))) := by
  simp only [evalAt, SymBinOp.constClass]
  rfl

/-- A 0/1 value is nonzero exactly when its condition holds (the route's arm selection `v != 0`). -/
theorem seqE_ite_ne_zero (c : Prop) [Decidable c] : ((if c then (1 : Int) else 0) != 0) = decide c := by
  split <;> simp_all

/-! ## Per-signal equations: a decision stays an `if` on the values it decides

The evaluation pass does not split the cycle at the design's decisions (an `if`, a `case` arm, an edge that may or may
not fire). It pushes each decision inward through `Res.ok`, pairs, lists and the commit, so the computed post view is
ONE list whose entries carry the decisions as `if`s on the values: the next value of each signal as its own equation
(`("q", if r.condTrue = true then … else …)`). A branch that refuses keeps the `if` at the `Res` level (no `.ok` to
merge with), so a refusal is never hidden. -/

theorem seqE_ite_ok {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then Res.ok a else Res.ok b) = Res.ok (if p then a else b) := by split <;> rfl

theorem seqE_ite_pair {α β : Type} (p : Prop) [Decidable p] (a c : α) (b d : β) :
    (if p then (a, b) else (c, d)) = (if p then a else c, if p then b else d) := by split <;> rfl

theorem seqE_ite_cons {α : Type} (p : Prop) [Decidable p] (x y : α) (xs ys : List α) :
    (if p then x :: xs else y :: ys) = (if p then x else y) :: (if p then xs else ys) := by split <;> rfl

theorem seqE_commit_ite (p : Prop) [Decidable p] (v : SvState) (q₁ q₂ : NbaQueue2) :
    commitNba2 v (if p then q₁ else q₂) = if p then commitNba2 v q₁ else commitNba2 v q₂ := by split <;> rfl

theorem seqE_resizeU_ite (p : Prop) [Decidable p] (a b : LVec) (w : Nat) :
    (if p then a else b).resizeU w = if p then a.resizeU w else b.resizeU w := by split <;> rfl

theorem seqE_width_ite (p : Prop) [Decidable p] (a b : LVec) :
    (if p then a else b).width = if p then a.width else b.width := by split <;> rfl

/-- The width of a literal vector. -/
theorem seqE_width_lit (bs : Array Logic) : (⟨bs⟩ : LVec).width = bs.size := rfl

/-- The commit of an empty queue changes nothing. -/
theorem seqE_commit_nil (v : SvState) : commitNba2 v [] = v := rfl

/-- The commit of a queue, one update at a time (so a queue that is an `if` is split by `seqE_commit_ite` before its
updates are applied, never unfolded into a `foldl` over an `if`). -/
theorem seqE_commit_cons (v : SvState) (u : String × Nat × LVec) (us : NbaQueue2) :
    commitNba2 v (u :: us) = commitNba2 (match SvState.lookup v u.1 with
      | some old => SvState.set v u.1 (old.insertAt u.2.1 u.2.2)
      | none => v) us := rfl

theorem seqE_append_ite {α : Type} (p : Prop) [Decidable p] (xs ys zs : List α) :
    xs ++ (if p then ys else zs) = if p then xs ++ ys else xs ++ zs := by split <;> rfl

theorem seqE_ite_append {α : Type} (p : Prop) [Decidable p] (xs ys zs : List α) :
    (if p then ys else zs) ++ xs = if p then ys ++ xs else zs ++ xs := by split <;> rfl

theorem seqE_ite_fst {α β : Type} (p : Prop) [Decidable p] (a b : α × β) :
    (if p then a else b).1 = if p then a.1 else b.1 := by split <;> rfl

theorem seqE_ite_snd {α β : Type} (p : Prop) [Decidable p] (a b : α × β) :
    (if p then a else b).2 = if p then a.2 else b.2 := by split <;> rfl

/-! ## Run-time selects: the index decision kept as a value

A run-time element read (`Expr2.index`) and a select target's window (`resolveLhs2` on `.index`) decide on the index
value (x/z or out of range: all x, or no write window, §11.5.1). The evaluation pass keeps that decision as a value
(`seqIndexRead`, `seqIndexWin`) instead of a `match` at the `Res` level, and evaluates the window resolver's fuel
evaluator by its fuel-free twin (`evalExpr2_eq_evalPure2`). -/

/-- `evalPure2`'s run-time element read, its decision a value. -/
def seqIndexRead (bv : LVec) (i? : Option Int) (w : Nat) : LVec :=
  match i? with
  | some i => if 0 ≤ i && (i + 1) * w ≤ bv.width then bv.extract (i.toNat * w) w else LVec.xVec w
  | none => LVec.xVec w

theorem seqE_evalPure2_index (st : SvState) (base idx : Expr2) (w : Nat) :
    evalPure2 st (.index base idx w) = (do
      let bv ← evalPure2 st base
      let iv ← evalPure2 st idx
      .ok (seqIndexRead bv (indexInt? idx iv) w)) := by
  rw [evalPure2_index]
  cases evalPure2 st base with
  | ok bv =>
      cases evalPure2 st idx with
      | ok iv =>
          simp only [Res.ok_bind, seqIndexRead]
          cases indexInt? idx iv with
          | none => rfl
          | some i =>
              by_cases hc : (decide (0 ≤ i) && decide ((i + 1) * (w : Int) ≤ (bv.width : Int))) = true <;>
                simp [hc]
      | timeout => rfl
      | unsupported m => rfl
  | timeout => rfl
  | unsupported m => rfl

/-- `resolveLhs2`'s window of a run-time select target, its decision a value (`none`: no write). -/
def seqIndexWin (old : LVec) (i? : Option Int) (w : Nat) : Option (Nat × Nat) :=
  match i? with
  | some i => if 0 ≤ i && (i + 1) * w ≤ old.width then some (i.toNat * w, w) else none
  | none => none

theorem seqE_resolveLhs2_index (fuel : Nat) (st : SvState) (n : String) (idx : Expr2) (w : Nat) :
    resolveLhs2 fuel st (.index n idx w) = (do
      let iv ← evalExpr2 fuel st idx
      match SvState.lookup st n with
      | none => .unsupported s!"unknown assignment target '{n}'"
      | some old => .ok (n, seqIndexWin old (indexInt? idx iv) w)) := by
  simp only [resolveLhs2]
  cases evalExpr2 fuel st idx with
  | ok iv =>
      simp only [Res.ok_bind]
      cases SvState.lookup st n with
      | none => rfl
      | some old =>
          simp only [seqIndexWin]
          cases indexInt? idx iv with
          | none => rfl
          | some i =>
              by_cases hc : (decide (0 ≤ i) && decide ((i + 1) * (w : Int) ≤ (old.width : Int))) = true <;>
                simp [hc]
  | timeout => rfl
  | unsupported m => rfl

/-! ## Memories: the write equation and the read equation through the evaluation pass

A memory's next contents come out of the evaluation pass as ONE write equation (`memWrite`) under the decisions that
issue it (pushed through `commitMemV`), its reads as ONE read equation (`memRd`) of the memory view the slot holds.
The route-level frame/trace bridge is `CoreMemDesign.cycleMV_memory_commit` (and its
`cycleMV_memory_write` specialization); clients that need only the memory post-state can use those lemmas without
opening the cycle evaluator. -/

theorem seqE_commitMemV_ite (p : Prop) [Decidable p] (mv : MemV) (q₁ q₂ : MemQV) :
    commitMemV mv (if p then q₁ else q₂) = if p then commitMemV mv q₁ else commitMemV mv q₂ := by split <;> rfl

/-- The commit of one issued element write is the write equation. -/
theorem seqE_commitMemV_memIss (mv : MemV) (n : String) (k? : Option Int) (x : LVec) :
    commitMemV mv (memIss n k? x) = memWrite mv n k? x := by
  simpa using commitMemV_memIss mv n k? x []

theorem seqE_memRd_ite (p : Prop) [Decidable p] (a b : MemV) (n : String) (k? : Option Int) (w : Nat) :
    memRd (if p then a else b) n k? w = if p then memRd a n k? w else memRd b n k? w := by split <;> rfl

theorem seqE_memIss_ite (p : Prop) [Decidable p] (n : String) (k? : Option Int) (x y : LVec) :
    memIss n k? (if p then x else y) = if p then memIss n k? x else memIss n k? y := by split <;> rfl

/-- A read of an element: of the element width, when every element of the memory view has it. -/
theorem seqE_memRd_width {mv : MemV} {n : String} {w : Nat} (h : ∀ k, (mv n k).width = w) (k? : Option Int) :
    (memRd mv n k? w).width = w := by
  cases k? with
  | none => simp [memRd, LVec.xVec, LVec.replicate, LVec.width]
  | some k => exact h k

/-! ## The knownness bridge: the route's own decision forms on known values

Known2's simp set turns the evaluator's operators on known values (`LVec.ofBitVec`) into `BitVec` terms. The cycle
equations carry, beside them, the route's decision forms: `condTrue` of a logical not, an edge-table test on bit 0, a
case equality. On known values each is a `Bool` of the `BitVec`s, so a per-signal equation on known state and inputs
becomes a `BitVec` equation (`ite_ofBitVec` folds the `if`s). -/

/-- `!x` reads true exactly when `x` is zero. -/
theorem seqK_lnot_condTrue {w : Nat} (x : BitVec w) :
    (evalUnaryOp .lnot (LVec.ofBitVec x)).condTrue = decide (x = 0#w) := by
  by_cases hx : x = 0#w <;> simp [evalUnaryOp, LVec.lnot, hx]

/-- Bit 0 of a known vector. -/
theorem seqK_bit0 {w : Nat} (x : BitVec w) (hw : 0 < w) :
    (LVec.ofBitVec x).bits[0]?.getD Logic.lx = Logic.ofBool (x.getLsbD 0) := by
  simp [LVec.getElem?_ofBitVec, hw]

/-- The edge table (§9.4.2) on known bits: a fall is 1 → 0. -/
theorem seqK_isNegedge (a b : Bool) : isNegedge (Logic.ofBool a) (Logic.ofBool b) = (a && !b) := by
  cases a <;> cases b <;> rfl

/-- The edge table on known bits: a rise is 0 → 1. -/
theorem seqK_isPosedge (a b : Bool) : isPosedge (Logic.ofBool a) (Logic.ofBool b) = (!a && b) := by
  cases a <;> cases b <;> rfl

/-- Case equality of known vectors is `BitVec` equality. -/
theorem seqK_beq {w : Nat} (x y : BitVec w) : (LVec.ofBitVec x == LVec.ofBitVec y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, LVec.ofBitVec_inj]

/-! The FIFO wrap test is a case-equality decision on a known 32-bit counter.  Keep this bridge in the
arithmetic layer so a symbolic `DEPTH` is discharged from its language-level bounds rather than by unfolding the
bitvector subtraction into modular arithmetic at every occurrence. -/

theorem seqK_eqLogical_u32_sub_one_zero {D : Nat} (hD : 2 ≤ D) (hD32 : D ≤ 2 ^ 32) :
    (LVec.ofBitVec (0#32)).eqLogical
        ((LVec.ofInt 32 (D : Int)).sub (LVec.ofInt 32 1)) = Logic.l0 := by
  rw [LVec.ofInt_eq_ofBitVec, LVec.ofInt_eq_ofBitVec]
  have hone : BitVec.ofInt 32 (1 : Int) = BitVec.ofNat 32 1 := by
    simpa using BitVec.ofInt_natCast 32 1
  rw [hone, LVec.sub_ofBitVec, LVec.eqLogical_ofBitVec]
  rw [← Logic.ofBool_false, Logic.ofBool_inj, decide_eq_false_iff_not]
  intro heq
  have hiff := LeanModels.Sv.Lib.ofNat_eq_ofNat_sub_one_iff
      (w := 32) (t := 0) (N := D) (by omega) hD32
  have hreach : 0 + 1 = D := hiff.mp (by simpa [heq])
  omega

theorem seqK_eqLogical_u32_sub_one_zero_condTrue {D : Nat} (hD : 2 ≤ D) (hD32 : D ≤ 2 ^ 32) :
    (LVec.ofLogic ((LVec.ofBitVec (0#32)).eqLogical
        ((LVec.ofInt 32 (D : Int)).sub (LVec.ofInt 32 1)))).condTrue = false := by
  rw [seqK_eqLogical_u32_sub_one_zero hD hD32]
  simp [LVec.ofLogic, LVec.condTrue]

/-- A known unsigned index resolves to its value when it is in the declared range, and to the no-op otherwise. -/
theorem seqK_index? {w : Nat} (m : MemShape) (a : BitVec w) :
    m.index? false (LVec.ofBitVec a) = if m.inRange (a.toNat : Int) then some (a.toNat : Int) else none := by
  simp [MemShape.index?, LVec.toNat?_ofBitVec]

/-! ## Procedural `for` loops: the header's value list and the loop's write equation

The route evaluates a loop header to its value list (`forValues2`); for `for (i = a; i < P; i++)` and `<=` against a
parameter (a step `i++` or `i = i + 1`) the library has the list in closed form at a symbolic bound
(`Loop2.forValues2_slt`, `_sle` and their `_nval` forms below: `intRange a n`). The passes rewrite the header by it and keep the loop as the fold over that list (`execLoopV`), in
closed form when every iteration is evaluated (`execLoopV_ok`: the concatenation of the iterations' updates over the
list); the commit of a loop of element writes is `memWriteL`. Nothing is unrolled: `intRange a n` at a symbolic `n`
has no cons cell to unfold. -/

/-- An index a loop computes (a 32-bit integer, `LVec.ofInt 32 i`) reads as itself when it is in `[0, 2^32)`. -/
theorem seqK_toNat?_ofInt32 {i : Int} (h0 : 0 ≤ i) (h1 : i < 4294967296) :
    (LVec.ofInt 32 i).toNat? = some i.toNat := by
  have h : (2 : Int) ^ 32 = 4294967296 := by decide
  have h' : (2 : Nat) ^ 32 = 4294967296 := by decide
  have he : i.emod ((2 : Int) ^ 32) = i := by
    rw [h]
    exact Int.emod_eq_of_lt h0 h1
  rw [LVec.ofInt, he, LVec.toNat?_ofNat, h']
  congr 1
  apply Nat.mod_eq_of_lt
  omega

/-- **The index decision at a loop's index**: an integer index `i` in `[0, 2^32)` resolves to the label `i` when it is
in the declared range, and to the no-op otherwise (§11.5.1). -/
theorem seqK_index?_ofInt32 (m : MemShape) {i : Int} (h0 : 0 ≤ i) (h1 : i < 4294967296) :
    m.index? false (LVec.ofInt 32 i) = if m.inRange i then some i else none := by
  simp [MemShape.index?, seqK_toNat?_ofInt32 h0 h1, Int.toNat_of_nonneg h0]

/-- The trip count of a loop whose header's value list is known. -/
theorem seqE_loopTrips_ok {env : IEnv} {it : String} {init cond step : PExpr} {values : List Int}
    (h : forValues2 env it init cond step = .ok values) : loopTrips env it init cond step = values.length := by
  simp [loopTrips, h]

/-- An element of a written memory has the element width when the old elements and the written value have it. -/
theorem seqE_memWrite_width {mv : MemV} {n : String} {k? : Option Int} {x : LVec} {w : Nat}
    (hmv : ∀ k, (mv n k).width = w) (hx : x.width = w) (k : Int) : (memWrite mv n k? x n k).width = w := by
  unfold memWrite
  split
  · exact hx
  · exact hmv k

/-- An element of a memory a loop wrote has the element width when the old elements and every written value have it. -/
theorem seqE_memWriteL_width {mv : MemV} {n : String} {vals : List Int} {key : Int → Option Int} {x : Int → LVec}
    {w : Nat} (hmv : ∀ k, (mv n k).width = w) (hx : ∀ i, (x i).width = w) (k : Int) :
    (memWriteL mv n vals key x n k).width = w :=
  memWriteL_width vals mv hmv (fun i _ => hx i) k

/-- A read of a memory a loop wrote, converted to the element width, is the read. -/
theorem seqE_resizeU_memRd_memWriteL {mv : MemV} {n : String} {vals : List Int} {key : Int → Option Int}
    {x : Int → LVec} {w : Nat} (h : ∀ k, (memWriteL mv n vals key x n k).width = w) (k? : Option Int) :
    (memRd (memWriteL mv n vals key x) n k? w).resizeU w = memRd (memWriteL mv n vals key x) n k? w :=
  LVec.resizeU_of_width (seqE_memRd_width h k?)

/-- A loop whose iterations issue nothing issues nothing. -/
theorem seqE_flatMap_nil {α β : Type} (l : List α) : (l.flatMap fun _ => ([] : List β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

end LeanModels.Sv.Kernel

namespace LeanModels.Sv.Loop2

/-! ### The ascending unit-step headers against a typed parameter

`forValues2_slt`/`_sle` read the bound from `IEnv.vals`. The clocked route binds a typed `int` parameter in
`IEnv.nvals` (its value with its width and signedness), where it is INT-class as well: the same closed form holds. -/

/-- **`for (it = s; it < e; step)` and `it <= e` against an INT-class bound `e`**, for a step of `+1` (`it++`,
`it = it + 1`): the bound evaluates to `B` whatever the iterator's value; the trips are `s, s+1, …` (`c.bound B - s`
of them, none when negative). `forValues2_up` is the instance `e = P`, a parameter bound in `IEnv.vals`, step
`it++`. The header's fuel (`forFuel2`) reads the bound with `evalInt`, so `hb` is the only premise on the bound. -/
theorem forValues2_up_of_evalInt {env : IEnv} {it : String} {rhs step : PExpr} {c : Cmp} {B : Int}
    (hc : c = .lt ∨ c = .le)
    (hstep : procStepDelta2 env it step = .ok 1)
    (hri : ∀ v, rhs.isInt (env.bindVal it v) = true) (hrv : ∀ v, evalInt (env.bindVal it v) rhs = .ok B)
    (hb : evalInt env rhs = .ok B) (s : Int) :
    forValues2 env it (.int s) (.binary c.op (.genvarRef it) rhs) step =
      .ok (intRange s (c.bound B - s).toNat) := by
  have hf : forFuel2 env it (.int s) (.binary c.op (.genvarRef it) rhs) step =
      .ok ((c.bound B - s).toNat + 2) := by
    rcases hc with rfl | rfl
    · by_cases hsb : s < B
      · have h1 : ¬ (B - s < 0) := by omega
        simp [forFuel2, procLoopIterator, procLoopAffine, Cmp.op, Cmp.bound, hb, hstep, Gen2.except_ok_bind, hsb, h1]
        rfl
      · have h1 : (B - s).toNat = 0 := by omega
        simp [forFuel2, procLoopIterator, procLoopAffine, Cmp.op, Cmp.bound, hb, hstep, Gen2.except_ok_bind, hsb, h1]
        rfl
    · by_cases hsb : s ≤ B
      · have h1 : ¬ (B - s + 1 < 0) := by omega
        have h2 : B + 1 - s = B - s + 1 := by omega
        simp [forFuel2, procLoopIterator, procLoopAffine, Cmp.op, Cmp.bound, hb, hstep, Gen2.except_ok_bind, hsb, h1, h2]
        rfl
      · have h1 : (B + 1 - s).toNat = 0 := by omega
        simp [forFuel2, procLoopIterator, procLoopAffine, Cmp.op, Cmp.bound, hb, hstep, Gen2.except_ok_bind, hsb, h1]
        rfl
  rw [forValues2]
  simp only [hf]
  simp only [forValuesFuel2, evalInt_int, hstep]
  rw [← TripSchema.toList_arith_one]
  have hg := guard_canon c hri hrv
  apply forValuesFuel2_go_arith _ s _ (by omega)
  · intro k hk
    obtain ⟨r, hr, hiff⟩ := hg (s + k * 1)
    exact ⟨r, hr, hiff.mpr (by
      rw [Cmp.holds_iff]; rcases hc with rfl | rfl <;> simp [Cmp.sign, Cmp.bound] at * <;> omega)⟩
  · obtain ⟨r, hr, hiff⟩ := hg (s + ((c.bound B - s).toNat : Nat) * 1)
    rw [hr]
    by_cases h0 : r = 0
    · rw [h0]
    · exact absurd (hiff.mp h0) (by
        rw [Cmp.holds_iff]; rcases hc with rfl | rfl <;> simp [Cmp.sign, Cmp.bound] <;> omega)

set_option linter.unusedVariables false in
/-- `forValues2_up_of_evalInt` with two further bound premises (`procBoundInt`, `procClosedInt`), written for the
closed-bound branch `forValues2` had before the exact 32-bit evaluator moved to `forValues2Exact`. The legacy
`forValues2` no longer branches on them, so they are unused here; the statement is kept as it was. -/
theorem forValues2_up_of {env : IEnv} {it : String} {rhs step : PExpr} {c : Cmp} {B : Int} (hc : c = .lt ∨ c = .le)
    (hstep : procStepDelta2 env it step = .ok 1)
    (hri : ∀ v, rhs.isInt (env.bindVal it v) = true) (hrv : ∀ v, evalInt (env.bindVal it v) rhs = .ok B)
    (hb : evalInt env rhs = .ok B) (hbound : procBoundInt env rhs = .ok B)
    (hclosed : procClosedInt rhs = false) (s : Int) :
    forValues2 env it (.int s) (.binary c.op (.genvarRef it) rhs) step =
      .ok (intRange s (c.bound B - s).toNat) :=
  forValues2_up_of_evalInt hc hstep hri hrv hb s

/-- `it = it + 1` steps by `1`. -/
theorem procStepDelta2_add_one (env : IEnv) (it : String) :
    procStepDelta2 env it (.binary (.m0 .add) (.genvarRef it) (.int 1)) = .ok 1 :=
  procStepDelta2_add (evalInt_int 1) (by decide)

/-- `for (it = s; it < P; it = it + 1)` and `it <= P` against a parameter bound in `IEnv.vals` (`forValues2_up` with
the step written as an assignment). -/
theorem forValues2_up_add {env : IEnv} {it p : String} {c : Cmp} (hc : c = .lt ∨ c = .le)
    (h : (env.vals.lookup p).isSome = true) (hne : p ≠ it) (s : Int) :
    forValues2 env it (.int s) (.binary c.op (.genvarRef it) (.paramRef p none))
        (.binary (.m0 .add) (.genvarRef it) (.int 1)) = .ok (intRange s (c.bound (envVal env p) - s).toNat) := by
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp h
  have hl : ∀ u, (env.bindVal it u).vals.lookup p = some B := fun u => by
    rw [vals_lookup_bindVal_ne u hne, hB]
  rw [envVal_of_lookup hB]
  exact forValues2_up_of_evalInt hc (procStepDelta2_add_one env it) (fun u => isInt_paramRef_of (hl u))
    (fun u => evalInt_paramRef_of (hl u)) (evalInt_paramRef_of hB) s

theorem forValues2_slt_add {env : IEnv} {it p : String} (h : (env.vals.lookup p).isSome = true) (hne : p ≠ it)
    (s : Int) :
    forValues2 env it (.int s) (.binary .slt (.genvarRef it) (.paramRef p none))
        (.binary (.m0 .add) (.genvarRef it) (.int 1)) = .ok (intRange s (envVal env p - s).toNat) :=
  forValues2_up_add (c := .lt) (.inl rfl) h hne s

theorem forValues2_sle_add {env : IEnv} {it p : String} (h : (env.vals.lookup p).isSome = true) (hne : p ≠ it)
    (s : Int) :
    forValues2 env it (.int s) (.binary .sle (.genvarRef it) (.paramRef p none))
        (.binary (.m0 .add) (.genvarRef it) (.int 1)) = .ok (intRange s (envVal env p + 1 - s).toNat) :=
  forValues2_up_add (c := .le) (.inr rfl) h hne s

/-- The value of a typed parameter (`IEnv.nvals`), 0 when unbound. -/
def nvalOf (env : IEnv) (p : String) : Int :=
  match env.nvals.lookup p with
  | some (v, _, _) => v
  | none => 0

/-- A typed `int` parameter: bound in `IEnv.nvals` at 32 bits signed, not in `IEnv.vals` (INT-class, read from
`nvals`) and not stale (`IEnv.stale`: `evalInt` refuses a stale name, so its value is not the bound one). -/
def nvalInt (env : IEnv) (p : String) : Bool :=
  ((env.vals.lookup p).isNone &&
    match env.nvals.lookup p with
    | some (_, 32, true) => true
    | _ => false) && decide (p ∉ env.stale)

/-- A typed `int` parameter as a loop bound, for a step of `+1`. -/
theorem forValues2_up_nval {env : IEnv} {it p : String} {step : PExpr} {c : Cmp} (hc : c = .lt ∨ c = .le)
    (hstep : procStepDelta2 env it step = .ok 1) (h : nvalInt env p = true) (hne : p ≠ it) (s : Int) :
    forValues2 env it (.int s) (.binary c.op (.genvarRef it) (.paramRef p none)) step =
      .ok (intRange s (c.bound (nvalOf env p) - s).toNat) := by
  simp only [nvalInt, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hn⟩, hs⟩ := h
  have hsu : ∀ u, p ∉ (env.bindVal it u).stale := fun _ => hs
  have hlv : ∀ u, (env.bindVal it u).vals.lookup p = none := fun u => by rw [vals_lookup_bindVal_ne u hne, hv]
  have hnv : ∀ u, (env.bindVal it u).nvals = env.nvals := fun _ => rfl
  cases hl : env.nvals.lookup p with
  | none => rw [hl] at hn; simp at hn
  | some t =>
      obtain ⟨B, w, sg⟩ := t
      have hval : nvalOf env p = B := by simp [nvalOf, hl]
      rw [hval]
      refine forValues2_up_of_evalInt hc hstep (fun u => ?_) (fun u => ?_) ?_ s
      · simp only [PExpr.isInt, hlv u, hnv u, Option.isSome_none, Bool.false_or]
        exact hn
      · simp only [evalInt, hlv u, hnv u, hl, hsu u, ↓reduceIte]
      · simp only [evalInt, hv, hl, hs, ↓reduceIte]

/-- `for (it = s; it < P; it++)` against a typed `int` parameter `P`. -/
theorem forValues2_slt_nval {env : IEnv} {it p : String} (h : nvalInt env p = true) (hne : p ≠ it) (s : Int) :
    forValues2 env it (.int s) (.binary .slt (.genvarRef it) (.paramRef p none)) (.unary .inc (.genvarRef it)) =
      .ok (intRange s (nvalOf env p - s).toNat) :=
  forValues2_up_nval (c := .lt) (.inl rfl) (procStepDelta2_inc env it) h hne s

/-- `for (it = s; it <= P; it++)` against a typed `int` parameter `P`. -/
theorem forValues2_sle_nval {env : IEnv} {it p : String} (h : nvalInt env p = true) (hne : p ≠ it) (s : Int) :
    forValues2 env it (.int s) (.binary .sle (.genvarRef it) (.paramRef p none)) (.unary .inc (.genvarRef it)) =
      .ok (intRange s (nvalOf env p + 1 - s).toNat) :=
  forValues2_up_nval (c := .le) (.inr rfl) (procStepDelta2_inc env it) h hne s

/-- `for (it = s; it < P; it = it + 1)` against a typed `int` parameter `P`. -/
theorem forValues2_slt_nval_add {env : IEnv} {it p : String} (h : nvalInt env p = true) (hne : p ≠ it) (s : Int) :
    forValues2 env it (.int s) (.binary .slt (.genvarRef it) (.paramRef p none))
        (.binary (.m0 .add) (.genvarRef it) (.int 1)) = .ok (intRange s (nvalOf env p - s).toNat) :=
  forValues2_up_nval (c := .lt) (.inl rfl) (procStepDelta2_add_one env it) h hne s

/-- `for (it = s; it <= P; it = it + 1)` against a typed `int` parameter `P`. -/
theorem forValues2_sle_nval_add {env : IEnv} {it p : String} (h : nvalInt env p = true) (hne : p ≠ it) (s : Int) :
    forValues2 env it (.int s) (.binary .sle (.genvarRef it) (.paramRef p none))
        (.binary (.m0 .add) (.genvarRef it) (.int 1)) = .ok (intRange s (nvalOf env p + 1 - s).toNat) :=
  forValues2_up_nval (c := .le) (.inr rfl) (procStepDelta2_add_one env it) h hne s

end LeanModels.Sv.Loop2

namespace LeanModels.Sv

theorem Expr2.idents_ite {p : Prop} [Decidable p] (t e : Expr2) :
    (if p then t else e).idents = if p then t.idents else e.idents := by
  split <;> rfl

/-! The clocked instantiation (`PDesign.instantiateCoreMem`) sets `exactLoops`, so its declaration widths are
`PType.widthExact` (`coreMemTypeWidth`) and its constants `evalConstInt`, the signed 32-bit evaluator after the
constant-function calls are closed (`closeTypeCalls` / `constCalls`, which rebuild a call-free bound or expression node
for node). Public handles on
`Param.lean`'s private `dimsWidthExact`, as `Gen2.lean` gives `PType.width`. -/

/-- A scalar packed type is one bit wide (exact evaluator). -/
theorem PType.widthExact_packed_nil (env : IEnv) (r : Option Nat) :
    (PType.packed [] r).widthExact env = .ok 1 := rfl

/-- Packed widths multiply, outermost dimension first (exact evaluator). -/
theorem PType.widthExact_packed_cons (env : IEnv) (d : PDim) (ds : List PDim) (r : Option Nat) :
    (PType.packed (d :: ds) r).widthExact env =
      (d.widthExact env >>= fun w => (PType.packed ds r).widthExact env >>= fun ws => .ok (w * ws)) := rfl

end LeanModels.Sv

open Lean Elab Tactic Meta in
elab "sv_seq_reject_early " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t := (← instantiateMVars d.type).consumeMData
  if t.isAppOfArity ``Eq 3 then
    let lhs := t.getArg! 1
    let rhs := t.getArg! 2
    let lhsRefusal := lhs.isAppOfArity ``LeanModels.Sv.Res.unsupported 2 ||
        lhs.isAppOf ``LeanModels.Sv.Res.timeout ||
        lhs.isConstOf ``LeanModels.Sv.Res.timeout
    let rhsOk := rhs.isAppOfArity ``LeanModels.Sv.Res.ok 2
    let lhsOk := lhs.isAppOfArity ``LeanModels.Sv.Res.ok 2
    let rhsRefusal := rhs.isAppOfArity ``LeanModels.Sv.Res.unsupported 2 ||
        rhs.isAppOf ``LeanModels.Sv.Res.timeout ||
        rhs.isConstOf ``LeanModels.Sv.Res.timeout
    if (lhsRefusal && rhsOk) || (lhsOk && rhsRefusal) then
      evalTactic (← `(tactic| cases $h:ident))

set_option maxRecDepth 100000 in
open LeanModels.Sv LeanModels.Sv.Kernel in
/-- The instantiation pass: the route's `do` block evaluated through its definitions' equation lemmas. -/
macro "sv_seq_inst_pass_cfg" d:ident " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic =>
  `(tactic| set_option maxRecDepth 100000 in
      simp (config := {maxSteps := 4000000, decide := $d, failIfUnchanged := false}) [-LeanModels.Sv.Res.bind_eq_ok,
      LeanModels.Sv.bindParamsRes,
      LeanModels.Sv.bindPackageParams, LeanModels.Sv.bindPackageEnums, LeanModels.Sv.bindLocals,
      LeanModels.Sv.bindLocalsLegacy,
      LeanModels.Sv.bindEnums, LeanModels.Sv.typedParamWidthsE, LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
      LeanModels.Sv.Kernel.coreMemSubstDecl, LeanModels.Sv.Kernel.coreMemSubstName,
      LeanModels.Sv.Kernel.coreMemDeclInitializers,
      LeanModels.Sv.Kernel.coreMemLocalDeclsProc, LeanModels.Sv.Kernel.coreMemLocalDeclsStmt,
      LeanModels.Sv.Kernel.coreMemLocalDeclsList, LeanModels.Sv.Kernel.coreMemLocalDeclsCase,
      LeanModels.Sv.Kernel.coreMemExpandList, LeanModels.Sv.bindParams, LeanModels.Sv.declConstType,
      LeanModels.Sv.PType.width_packed_cons, LeanModels.Sv.PType.width_packed_nil, LeanModels.Sv.PDim.width,
      LeanModels.Sv.Kernel.coreMemTypeWidth, LeanModels.Sv.PType.widthExact_packed_cons,
      LeanModels.Sv.PType.widthExact_packed_nil, LeanModels.Sv.PDim.widthExact, LeanModels.Sv.evalConstInt,
      LeanModels.Sv.constCalls, LeanModels.Sv.PExpr.elabConst, LeanModels.Sv.PExpr.elabConstList,
      LeanModels.Sv.closeTypeCalls, LeanModels.Sv.buildElemsCalls,
      LeanModels.Sv.Kernel.CoreMemDesign.loopsCert, LeanModels.Sv.Kernel.CoreMemProc.loopsCert,
      LeanModels.Sv.Kernel.CoreMemProc.listLoopsCert, LeanModels.Sv.PDesign.edgeHasLoop,
      LeanModels.Sv.PProcess.edgeHasLoop, LeanModels.Sv.PProcess.listEdgeHasLoop, LeanModels.Sv.GenItem.edgeHasLoop,
      LeanModels.Sv.GenItem.listEdgeHasLoop,
      LeanModels.Sv.PStmt.loopsCert, LeanModels.Sv.PStmt.optLoopsCert, LeanModels.Sv.PStmt.listLoopsCert,
      LeanModels.Sv.PStmt.itemsLoopsCert, LeanModels.Sv.PStmt.hasLoop, LeanModels.Sv.PStmt.optHasLoop,
      LeanModels.Sv.PStmt.listHasLoop, LeanModels.Sv.PStmt.itemsHasLoop, LeanModels.Sv.forLoopCert,
      LeanModels.Sv.loopCmpCert, LeanModels.Sv.procLoopIterator, LeanModels.Sv.procLoopAffine, LeanModels.Sv.procStepDelta2,
      LeanModels.Sv.procStepDelta2Exact,
      LeanModels.Sv.PExpr.isInt,
      LeanModels.Sv.evalIntExact, LeanModels.Sv.evalIntExactRec,
      LeanModels.Sv.IEnv.exactIntVal?, LeanModels.Sv.IEnv.intVal?,
      LeanModels.Sv.SymBinOp.intArith, LeanModels.Sv.CombView.canonInt32_of_bounds,
      LeanModels.Sv.Kernel.coreMemExactSelect,
      LeanModels.Sv.IEnv.bindNVal, LeanModels.Sv.IEnv.withPDims, LeanModels.Sv.Kernel.coreMemDeclNamesUnique,
      LeanModels.Sv.Kernel.coreMemMetadataDecls, LeanModels.Sv.Kernel.coreMemMetadataDecl,
      LeanModels.Sv.Kernel.coreMemMetadataType, LeanModels.Sv.Kernel.coreMemMetadataIsOutput,
      LeanModels.Sv.Kernel.coreMemFirstUnsupportedOther,
      LeanModels.Sv.Kernel.buildScalarDecls1, LeanModels.Sv.Kernel.instScalarDecl1, LeanModels.Sv.buildElems,
      LeanModels.Sv.Kernel.buildMemDecls1, LeanModels.Sv.Kernel.coreMemMemoryWidths1,
      LeanModels.Sv.PDecl.memShapeWithId?, LeanModels.Sv.evalMemDims, LeanModels.Sv.evalMemDim,
      LeanModels.Sv.Kernel.buildAggDecls1, LeanModels.Sv.Kernel.PDecl.aggregateType?,
      LeanModels.Sv.Kernel.coreMemResolvedNetNames,
      LeanModels.Sv.Kernel.coreMemNetDecls, LeanModels.Sv.Kernel.CoreMemProc.ofPProcessAt,
      LeanModels.Sv.Kernel.CoreMemProc.ofPProcess, LeanModels.Sv.dimTable, LeanModels.Sv.dimTableStep,
      LeanModels.Sv.evalDims, LeanModels.Sv.evalInt, LeanModels.Sv.Kernel.seqE_except_ok_bind,
      LeanModels.Sv.Kernel.seqE_except_mapError_ok, LeanModels.Sv.Kernel.seqE_except_pure, List.lookup,
      LeanModels.Sv.Kernel.CoreMemDesign.compileAssigns, LeanModels.Sv.Kernel.CoreMemDesign.compileCombReads,
      LeanModels.Sv.Kernel.CoreMemDesign.compileImplicitReads, LeanModels.Sv.Kernel.CoreMemDesign.scalarWidth?,
      LeanModels.Sv.Kernel.Elab.resolve, LeanModels.Sv.Kernel.resolveAux, LeanModels.Sv.Kernel.Elab.declOf,
      LeanModels.Sv.Kernel.coreMemClockResetViol_none, LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
      LeanModels.Sv.Kernel.coreMemGeneratedNetAllowed, LeanModels.Sv.Kernel.coreMemNetMetadataAllowed,
      LeanModels.Sv.Kernel.coreMemNetDriverAllowed,
      LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
      LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
      LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
      LeanModels.Sv.Kernel.coreMemUnsupportedProcViol,
      LeanModels.Sv.Kernel.coreMemCombSelfReadViolEnv,
      LeanModels.Sv.Kernel.coreMemLatchSelfReadViol,
      LeanModels.Sv.Kernel.coreMemEventSelfReadViol,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList,
      LeanModels.Sv.Kernel.CoreMemProc.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.optCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.listCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.itemsCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.coreMemCaseMemoryWidthSafe,
      LeanModels.Sv.Kernel.coreMemEventSourceMultiWriteViol, LeanModels.Sv.Kernel.coreMemFirstRepeatedEventSource,
      LeanModels.Sv.Kernel.coreMemEventSources, LeanModels.Sv.Kernel.coreMemSourceWrittenTwiceInBody,
      LeanModels.Sv.Kernel.coreMemWritesNameTwice, LeanModels.Sv.Kernel.coreMemProcWrites,
      LeanModels.Sv.Kernel.coreMemStmtWrites, LeanModels.Sv.Kernel.coreMemStmtWritesList,
      LeanModels.Sv.Kernel.coreMemExpandItem,
      LeanModels.Sv.Kernel.coreMemUnsupportedProcViol, LeanModels.Sv.Kernel.coreMemUnsupportedStmt,
      LeanModels.Sv.Kernel.coreMemUnsupportedStmtList, LeanModels.Sv.Kernel.coreMemUnsupportedCase,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRaceViol,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRace,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRaceAt,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRacePair,
      LeanModels.Sv.Kernel.coreMemHasCommonEventSource,
      LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
      LeanModels.Sv.Kernel.coreMemPProcessReadNames,
      LeanModels.Sv.Kernel.coreMemAssignSources,
      LeanModels.Sv.Kernel.coreMemReadNamesThroughAssign,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRacePairThroughAssign,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRaceAtThroughAssign,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRaceThroughAssignFrom,
      LeanModels.Sv.Kernel.coreMemEdgeBlockingReadRaceThroughAssign,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWriteViol,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWrite,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWriteAt,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWritePair,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWriteThroughAssign,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWriteThroughAssignFrom,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWriteAtThroughAssign,
      LeanModels.Sv.Kernel.coreMemEdgeMultipleWritePairThroughAssign,
      LeanModels.Sv.Kernel.coreMemHasCommonEventSource,
      LeanModels.Sv.Kernel.coreMemHasCommonEventSourceThroughAssign,
      LeanModels.Sv.Kernel.coreMemLevelEventReactiveViolReport,
      LeanModels.Sv.Kernel.coreMemLevelEventReactiveViol,
      LeanModels.Sv.Kernel.coreMemLevelEventReactiveAt,
      LeanModels.Sv.Kernel.coreMemLevelEventReactivePair,
      LeanModels.Sv.Kernel.coreMemInputEdgeWithCombTimeZeroViol,
      LeanModels.Sv.Kernel.coreMemHasTimeZeroWriter,
      LeanModels.Sv.Kernel.coreMemFirstTimeZeroEventSourceFor,
      LeanModels.Sv.Kernel.coreMemSourceWrittenAtTimeZeroFor,
      LeanModels.Sv.Kernel.coreMemTimeZeroSourceWritesFor,
      LeanModels.Sv.Kernel.coreMemPProcessEdgeEvents,
      LeanModels.Sv.Kernel.coreMemEventEdgesOverlap,
      LeanModels.Sv.Kernel.coreMemEventSourcesThroughAssign,
      LeanModels.Sv.Kernel.coreMemReactiveDriverSources,
      LeanModels.Sv.Kernel.coreMemDriverSources,
      LeanModels.Sv.Kernel.coreMemReadNamesThroughDrivers,
      LeanModels.Sv.Kernel.coreMemProcWriteLhss,
      LeanModels.Sv.Kernel.coreMemStmtWriteLhss,
      LeanModels.Sv.Kernel.coreMemStmtWriteLhssList,
      LeanModels.Sv.Kernel.coreMemCaseWriteLhss,
      LeanModels.Sv.Kernel.coreMemLhsMayOverlap,
      LeanModels.Sv.Kernel.coreMemLhsRoot,
      LeanModels.Sv.Kernel.coreMemCombSelfReadViol,
      LeanModels.Sv.Kernel.coreMemStmtReadBeforeWritesFrom,
      LeanModels.Sv.Kernel.coreMemStmtReadBeforeWritesListFrom,
      LeanModels.Sv.Kernel.coreMemPreemptiveBlockingViolReport,
      LeanModels.Sv.Kernel.coreMemScheduleGate,
      LeanModels.Sv.Kernel.coreMemPreemptiveBlockingViol,
      LeanModels.Sv.Kernel.coreMemPreemptiveBlockingViolAt,
      LeanModels.Sv.Kernel.coreMemPreemptiveBlockingPair,
      LeanModels.Sv.Kernel.coreMemPProcessAllReadNames,
      LeanModels.Sv.Kernel.coreMemPProcessReactive,
      LeanModels.Sv.Kernel.coreMemCaseWrites, LeanModels.Sv.Kernel.coreMemSourceHasBlockingWrite,
      LeanModels.Sv.Kernel.coreMemProcBlockingWrites, LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
      LeanModels.Sv.Kernel.coreMemStmtBlockingWritesList, LeanModels.Sv.Kernel.coreMemCaseBlockingWrites,
      LeanModels.Sv.Kernel.coreMemLatchSelfReadViol,
      LeanModels.Sv.Kernel.coreMemHasEventProcess,
      LeanModels.Sv.Kernel.coreMemEventSelfReadViol,
      LeanModels.Sv.Kernel.coreMemFirstTimeZeroEventSourceFor,
      LeanModels.Sv.Kernel.coreMemSourceWrittenAtTimeZeroFor,
      LeanModels.Sv.Kernel.coreMemTimeZeroSourceWritesFor,
      LeanModels.Sv.Kernel.coreMemPortAliasAtTimeZero,
      LeanModels.Sv.Kernel.coreMemTimeZeroSourceWrites,
      LeanModels.Sv.Kernel.coreMemTimeZeroProcWrites,
      LeanModels.Sv.Kernel.coreMemInputPortB,
      LeanModels.Sv.Kernel.coreMemHasTimeZeroWriter,
      LeanModels.Sv.Kernel.coreMemTimeZeroEventSourceViol, LeanModels.Sv.Kernel.coreMemFirstTimeZeroEventSource,
      LeanModels.Sv.Kernel.coreMemPAssignMemoryTopoB, LeanModels.Sv.Kernel.coreMemHasEdgeProc,
      LeanModels.Sv.Kernel.coreMemPAssignTarget,
      LeanModels.Sv.Kernel.coreMemPAssignValue, LeanModels.Sv.Kernel.coreMemPAssignUsesMemory,
      LeanModels.Sv.Kernel.coreMemPAssignTargets, LeanModels.Sv.Kernel.coreMemPExprHasMemory,
      LeanModels.Sv.Kernel.coreMemPExprHasMemoryList, LeanModels.Sv.Kernel.coreMemPLhsHasMemory,
      LeanModels.Sv.Kernel.coreMemPLhsHasMemoryList, LeanModels.Sv.Kernel.coreMemCombDependencyViol,
      LeanModels.Sv.Kernel.coreMemReactiveDependencyViol, LeanModels.Sv.Kernel.coreMemAssignReactiveChainViol,
      LeanModels.Sv.Kernel.coreMemAssignReactiveChainViolAt, LeanModels.Sv.Kernel.coreMemReactiveProc,
      LeanModels.Sv.Kernel.coreMemReactiveWrites, LeanModels.Sv.Kernel.coreMemReactiveReads,
      LeanModels.Sv.Kernel.coreMemReactiveLaterWrites, LeanModels.Sv.Kernel.coreMemFirstReadIn,
      LeanModels.Sv.Kernel.coreMemStmtReadNames, LeanModels.Sv.Kernel.coreMemStmtReadNamesList,
      LeanModels.Sv.Kernel.coreMemCaseReadNames, LeanModels.Sv.Kernel.coreMemLhsReadNames,
      LeanModels.Sv.Kernel.coreMemLhsReadNamesList, LeanModels.Sv.Kernel.coreMemSignalNames,
      LeanModels.Sv.Kernel.coreMemSignalNamesList,
      $ls,*] at $h:ident)

/-! The admission predicates in the first pass are closed Boolean checks.  Asking simp's generic `decide` discharge to
re-prove them at every process also unfolds the whole process list repeatedly; ordinary reduction plus the named
equations above is sufficient and keeps each check local to the term being normalized.  The follow-up pass retains
`decide` for sized constants and conditional-generate arms, where it is part of the arithmetic normalization route. -/
macro "sv_seq_inst_pass" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic =>
  `(tactic| sv_seq_inst_pass_cfg false [$ls,*] at $h:ident)

/-- The arithmetic pass: side conditions on the parameters, by `omega` from the context. It gets the instantiation
passes' step budget: the exact evaluator wraps every constant node in `canonInt 32 true`, and the default budget
ran out before the last wrap was removed (the caller runs it under `try`, so that left the instantiation stuck).
It also closes the loop range certificate of `PDesign.instantiateCoreMem` (each `inIntRange` atom by
`inIntRange_eq_true`, its bounds by `omega`): when the first pass already reaches the normal form, the second pass
makes no progress and its arithmetic pass never runs. -/
macro "sv_seq_arith_pass" " at " h:ident : tactic =>
  `(tactic| simp (config := {maxSteps := 4000000}) (disch := omega) only [LeanModels.Sv.CombView.canonInt32_of_bounds,
      LeanModels.Sv.Kernel.seqE_natAbs_sub_one_add_one, LeanModels.Sv.Kernel.seqE_natAbs_sub_one,
      Nat.sub_add_cancel, decide_eq_true_eq, LeanModels.Sv.inIntRange_eq_true, eq_self, true_and, and_true,
      ite_true] at $h:ident)

/-- The instantiation pass with the sized constant expressions (a parameter of an unsigned type, the condition of a
conditional generate construct) and the route's generate expansion of a conditional arm. Run only on an instantiation
the first pass leaves short of its normal form, so a design without these constructs costs what it did. -/
macro "sv_seq_inst_pass2" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic =>
  `(tactic| sv_seq_inst_pass_cfg true [$ls,*, LeanModels.Sv.evalSized, LeanModels.Sv.ctype,
      LeanModels.Sv.PExpr.pushedTarget, LeanModels.Sv.SymBinOp.constClass, LeanModels.Sv.Kernel.seqE_evalAt_int,
      LeanModels.Sv.Kernel.seqE_evalAt_param, LeanModels.Sv.Kernel.seqE_evalAt_sub,
      LeanModels.Sv.Kernel.seqE_evalAt_add, LeanModels.Sv.Kernel.seqE_evalAt_mul,
      LeanModels.Sv.Kernel.seqE_evalAt_clog2,
      LeanModels.Sv.Kernel.seqE_evalAt_eq, LeanModels.Sv.Kernel.seqE_evalAt_ne, LeanModels.Sv.Kernel.seqE_evalAt_slt,
      LeanModels.Sv.Kernel.seqE_evalAt_sle, LeanModels.Sv.Kernel.seqE_evalAt_sgt, LeanModels.Sv.Kernel.seqE_evalAt_sge,
      LeanModels.Sv.Kernel.seqE_evalAt_lt, LeanModels.Sv.Kernel.seqE_evalAt_le, LeanModels.Sv.Kernel.seqE_evalAt_gt,
      LeanModels.Sv.Kernel.seqE_evalAt_ge, LeanModels.Sv.evalGenGuard,
      LeanModels.Sv.Kernel.coreMemExpandItem, LeanModels.Sv.Kernel.coreMemGeneratedDeclsItem,
      LeanModels.Sv.Kernel.coreMemBindVals, LeanModels.Sv.Kernel.coreMemScopeEnv,
      LeanModels.Sv.Kernel.coreMemSubstProcess, LeanModels.Sv.Kernel.coreMemSubstStmt,
      LeanModels.Sv.Kernel.coreMemSubstStmtOpt, LeanModels.Sv.Kernel.coreMemSubstStmtList,
      LeanModels.Sv.Kernel.coreMemSubstCaseItems, LeanModels.Sv.Kernel.coreMemSubstExpr,
      LeanModels.Sv.Kernel.coreMemSubstLhs, LeanModels.Sv.Kernel.coreMemSubstDecl,
      LeanModels.Sv.Kernel.coreMemSubstType, LeanModels.Sv.Kernel.coreMemSubstDim, and_assoc] at $h:ident)

/-- The arithmetic pass after `sv_seq_inst_pass2`: the unsigned 32-bit wraps and the generate conditions, by `omega`
from the context (the same step budget as `sv_seq_arith_pass`). -/
macro "sv_seq_arith_pass2" " at " h:ident : tactic =>
  `(tactic| simp (config := {maxSteps := 4000000}) (disch := omega) only [LeanModels.Sv.CombView.canonInt32_of_bounds,
      LeanModels.Sv.CombView.convertConst32, LeanModels.Sv.CombView.convertConst1_ite,
      LeanModels.Sv.Kernel.seqE_ite_ne_zero,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList,
      LeanModels.Sv.Kernel.CoreMemProc.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.optCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.listCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.itemsCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.coreMemCaseMemoryWidthSafe,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, if_pos, if_neg,
      LeanModels.Sv.Kernel.seqE_canonU32_of_bounds, LeanModels.Sv.Kernel.seqE_convertU32_of_bounds,
      LeanModels.Sv.Kernel.seqE_emod_32,
      LeanModels.Sv.Kernel.seqE_clog2_pos, LeanModels.Sv.CombView.clog2_le,
      LeanModels.Sv.Kernel.seqE_natAbs_sub_one_add_one, LeanModels.Sv.Kernel.seqE_natAbs_sub_one,
      LeanModels.Sv.Kernel.seqE_natAbs_add_sub_one_add_one, Nat.sub_add_cancel,
      LeanModels.Sv.inIntRange_eq_true, eq_self, true_and, and_true, ite_true] at $h:ident)

theorem coreMem_guard_inj {a E : LeanModels.Sv.Kernel.CoreMemDesign} {msg : String}
    (hg : (if LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList
        a.env a.elems a.memories a.processes.toList = true then
      LeanModels.Sv.Res.ok a else LeanModels.Sv.Res.unsupported msg) =
        LeanModels.Sv.Res.ok E) : a = E := by
  by_cases hp : LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList
      a.env a.elems a.memories a.processes.toList = true
  · rw [if_pos hp] at hg
    exact LeanModels.Sv.Res.ok.inj hg
  · have hbad : LeanModels.Sv.Res.unsupported msg = LeanModels.Sv.Res.ok E := by
      rw [if_neg hp] at hg
      exact hg
    cases hbad

/-- The extra loop certificate guards the same design as the memory-width check.
An accepted route has passed both, even when neither check reduces symbolically. -/
theorem coreMem_loop_guard_inj {a E : LeanModels.Sv.Kernel.CoreMemDesign} {msg reason : String}
    {p : Prop} [Decidable p]
    (hg : (if p then
      if LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList
          a.env a.elems a.memories a.processes.toList = true then
        LeanModels.Sv.Res.ok a else LeanModels.Sv.Res.unsupported msg
      else LeanModels.Sv.Res.unsupported reason) = LeanModels.Sv.Res.ok E) : a = E := by
  split at hg
  · exact coreMem_guard_inj hg
  · contradiction

/-! A successful route can expose the width-refusal guard as a `match` even
after the surrounding binds have been simplified.  Extracting the `none`
branch from the result equation is safe and avoids dependent elimination on
the still-open match. -/
theorem narrowTargetExprWidthRefusal_none_of_ok
    {d : LeanModels.Sv.PDesign} {env : LeanModels.Sv.IEnv}
    {α : Type} {a b : α}
    (h : (match d.narrowTargetExprWidthRefusal env with
      | some msg => LeanModels.Sv.Res.unsupported msg
      | none => LeanModels.Sv.Res.ok a) = LeanModels.Sv.Res.ok b) :
    d.narrowTargetExprWidthRefusal env = none := by
  cases hw : d.narrowTargetExprWidthRefusal env <;> simp [hw] at h ⊢

open Lean Elab Tactic Meta in
/-- Rewrite a successful intermediate result into the continuation only after
both sides have reduced to `.ok`.  Rewriting the route avoids dependent
elimination of proof-carrying witnesses. -/
elab "sv_seq_ok_rewrite " h:ident " in " route:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t := (← instantiateMVars d.type).consumeMData
  if t.isAppOfArity ``Eq 3 then
    let lhs := t.getArg! 1
    let rhs := t.getArg! 2
    if lhs.isAppOfArity ``LeanModels.Sv.Res.ok 2 &&
        rhs.isAppOfArity ``LeanModels.Sv.Res.ok 2 then
      evalTactic (← `(tactic| have hb := LeanModels.Sv.Res.ok.inj $h:ident; rw [← hb] at $route:ident))

open Lean Elab Tactic Meta in
/-- Close a bind branch whose result is a refusal.  Successful `.ok` equations
are left untouched because their right-hand witness may occur in dependent
continuation proofs. -/
elab "sv_seq_reject " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t := (← instantiateMVars d.type).consumeMData
  if t.isAppOfArity ``Eq 3 then
    let lhs := t.getArg! 1
    let rhs := t.getArg! 2
    -- Never dependent-eliminate while the other side is still a match.  In
    -- particular, a refusal can be the left side of `h` while the route on
    -- the right has not reduced past `narrowTargetExprWidthRefusal`; `cases`
    -- then tries to solve an equation against that unresolved match and
    -- fails before the caller can simplify it.  Wait until both sides are
    -- explicit result constructors.
    let lhsRefusal := lhs.isAppOfArity ``LeanModels.Sv.Res.unsupported 2 ||
        lhs.isAppOf ``LeanModels.Sv.Res.timeout ||
        lhs.isConstOf ``LeanModels.Sv.Res.timeout
    let rhsOk := rhs.isAppOfArity ``LeanModels.Sv.Res.ok 2
    let lhsOk := lhs.isAppOfArity ``LeanModels.Sv.Res.ok 2
    let rhsRefusal := rhs.isAppOfArity ``LeanModels.Sv.Res.unsupported 2 ||
        rhs.isAppOf ``LeanModels.Sv.Res.timeout ||
        rhs.isConstOf ``LeanModels.Sv.Res.timeout
    -- Equal refusal constructors are a normalized route, not a
    -- contradiction.  Keep that equation available to the stage runner so
    -- its `.ok` predicate can close the branch.  Eliminate only a refusal-vs-
    -- success mismatch.
    if (lhsRefusal && rhsOk) || (lhsOk && rhsRefusal) then
      evalTactic (← `(tactic| cases $h:ident))

open Lean Elab Tactic Meta in
/-- Succeeds when `h` is an instantiation in normal form, `<the design as a structure literal> = E` (then no further
instantiation pass is run: a design without a conditional generate construct costs one pass, as before). -/
elab "sv_seq_inst_done " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t := (← instantiateMVars d.type).consumeMData
  unless t.isAppOfArity ``Eq 3 &&
      (t.getArg! 1).consumeMData.isAppOf ``LeanModels.Sv.Kernel.CoreMemDesign.mk do
    throwError "sv_seq_inst: the instantiation is not in normal form"

macro "sv_seq_inst_done_finish" h:ident g:ident out:ident : tactic =>
  `(tactic| (
    sv_seq_inst_done $h
    first | have hga := coreMem_guard_inj $g | have hga := coreMem_loop_guard_inj $g
    have hnew := Eq.trans $h hga
    replace $out := hnew
  ))

syntax "sv_seq_inst_flatten " ident : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| sv_seq_inst_flatten $h:ident) => withMainContext do
      let d ← getLocalDeclFromUserName h.getId
      let t0 := (← instantiateMVars d.type).consumeMData
      -- `subst` may expose the successful equation in the reverse
      -- orientation (`.ok E = route`).  Normalize that orientation before
      -- deciding whether the route is a bind or a terminal refusal.
      if t0.isAppOfArity ``Eq 3 &&
          (t0.getArg! 1).isAppOfArity ``LeanModels.Sv.Res.ok 2 &&
          !(t0.getArg! 2).isAppOfArity ``LeanModels.Sv.Res.ok 2 then
        evalTactic (← `(tactic| symm at $h:ident))
      let t := (← instantiateMVars d.type).consumeMData
      let shouldFlatten ←
        if t.isAppOfArity ``Eq 3 then
          let rhs := t.getArg! 2
          -- A successful route that has already reduced to a structure
          -- literal needs no bind inversion.  Restrict flattening to an
          -- actual `Res.bind` so the inversion script does not rewrite a
          -- plain `ok design = ok E` equation.
          pure (rhs.isAppOfArity ``LeanModels.Sv.Res.ok 2 &&
            !(t.getArg! 1).isAppOfArity ``LeanModels.Sv.Res.ok 2)
        else
          pure (t.isAppOf ``Exists)
      let shouldReject ←
        if t.isAppOfArity ``Eq 3 then
          let rhs := t.getArg! 2
          pure (rhs.isAppOf ``LeanModels.Sv.Res.timeout ||
            rhs.isConstOf ``LeanModels.Sv.Res.timeout ||
            rhs.isAppOfArity ``LeanModels.Sv.Res.unsupported 2)
        else
          pure false
      if shouldReject then
        -- A refusal/timeout result is already the terminal route.  Do not
        -- unfold the whole evaluator here.  The caller's equality to a
        -- constructor closes by contradiction once the route has reduced.
        evalTactic (← `(tactic| (
          (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
            -- Refusal routes need the guard's constructor exposed so
            -- `sv_seq_reject` can close them.  Successful routes deliberately
            -- avoid this walk and use `narrowTargetExprWidthRefusal_none_of_ok`.
            LeanModels.Sv.PDesign.narrowTargetExprWidthRefusal,
            LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
            LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
            LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
            LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
            LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
            LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
            LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
            LeanModels.Sv.narrowTargetExprWidthAssign,
            LeanModels.Sv.narrowTargetExprWidthAssignDirect,
            LeanModels.Sv.narrowTargetExprWidthAssignL,
            LeanModels.Sv.PExpr.directDefaultWidth?,
            LeanModels.Sv.PType.defaultWidth?,
            LeanModels.Sv.declWidthFromDims?,
            LeanModels.Sv.findDeclByName,
            LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
            LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
            LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
            LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
            LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
            LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
            LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
            LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
            LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
            LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
            LeanModels.Sv.Kernel.coreMemSignalNames,
            LeanModels.Sv.Kernel.coreMemSignalNamesList,
            LeanModels.Sv.Kernel.coreMemLhsRoot,
            LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
            LeanModels.Sv.Kernel.coreMemUnsupportedProcViol,
            LeanModels.Sv.Kernel.coreMemCombSelfReadViolEnv,
            LeanModels.Sv.Kernel.coreMemLatchSelfReadViol,
            LeanModels.Sv.Kernel.coreMemEventSelfReadViol,
            LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafe,
            LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList,
            LeanModels.Sv.Kernel.CoreMemProc.caseMemoryWidthsSafe,
            LeanModels.Sv.Kernel.PStmt.caseMemoryWidthsSafe,
            LeanModels.Sv.Kernel.PStmt.optCaseMemoryWidthsSafe,
            LeanModels.Sv.Kernel.PStmt.listCaseMemoryWidthsSafe,
            LeanModels.Sv.Kernel.PStmt.itemsCaseMemoryWidthsSafe,
            LeanModels.Sv.Kernel.coreMemCaseMemoryWidthSafe] at $h:ident)
          (try sv_seq_reject $h:ident)
          (try simp_all (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) [
            LeanModels.Sv.PDesign.narrowTargetExprWidthRefusal,
            LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
            LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
            LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
            LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
            LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
            LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
            LeanModels.Sv.narrowTargetExprWidthAssign,
            LeanModels.Sv.narrowTargetExprWidthAssignDirect,
            LeanModels.Sv.narrowTargetExprWidthAssignL,
            LeanModels.Sv.PExpr.directDefaultWidth?,
            LeanModels.Sv.PType.defaultWidth?,
            LeanModels.Sv.declWidthFromDims?,
            LeanModels.Sv.findDeclByName,
            LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
            LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
            LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
            LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
            LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
            LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
            LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
            LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
            LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
            LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
            LeanModels.Sv.Kernel.coreMemSignalNames,
            LeanModels.Sv.Kernel.coreMemSignalNamesList,
            LeanModels.Sv.Kernel.coreMemLhsRoot,
            LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName])
          -- Evaluate a newly exposed loop certificate before splitting the
          -- terminal guard. A split would leave the certificate in a fresh
          -- hypothesis outside the scope of the arithmetic pass on `h`.
          (try sv_seq_inst_pass [] at $h:ident)
          (try sv_seq_arith_pass at $h:ident)
          all_goals (try (split at $h:ident <;> try sv_seq_reject $h:ident))
          (try sv_seq_inst_pass2 [] at $h:ident)
          (try sv_seq_arith_pass2 at $h:ident)
          all_goals (try (split at $h:ident <;> try sv_seq_reject $h:ident))
          (try sv_seq_reject $h:ident)
        )))
      else if shouldFlatten then
        if t.isAppOf ``Exists then
          evalTactic (← `(tactic| (
            rcases $h:ident with ⟨a, ⟨b, hroute⟩, hguard⟩
            -- The existential route can still retain the refusal/continuation
            -- matches around its first bind.  Expose that bind before applying
            -- the inversion lemma.  The first equation is kept separate so
            -- the intermediate result is closed before the continuation bind
            -- is opened.
            (try sv_seq_inst_pass [] at hroute)
            -- The array-memory route can leave nested declaration-width and
            -- arithmetic redexes after the first pass. Run the same bounded
            -- follow-up passes used by the main instantiation macro before
            -- flattening the two bind equations.
            (try sv_seq_arith_pass at hroute)
            (try sv_seq_inst_pass2 [] at hroute)
            (try sv_seq_arith_pass2 at hroute)
            -- `instantiateCoreMemUnchecked` itself is a bind whose first
            -- equation is still existential after the outer bind inversion.
            -- Flatten that nested route before inspecting `hroute.1` below.
            -- The empty local-parameter list is a separate recursive helper
            -- whose equation is intentionally excluded from the broad pass.
            -- Reduce it here, under the existential, before exposing the
            -- continuation bind.
            -- The empty-list equation leaves an existential witness for the
            -- environment.  Include the two standard existential equations
            -- so `env = a ∧ P a` is substituted to `P env` before the
            -- continuation bind is inspected.
            (try simp only [LeanModels.Sv.bindLocalsLegacy,
              LeanModels.Sv.Res.ok.injEq, reduceCtorEq,
              exists_eq_left', exists_eq_right'] at hroute)
            (try sv_seq_inst_flatten hroute)
            (try sv_seq_inst_pass2 [] at hroute)
            (try sv_seq_arith_pass2 at hroute)
            (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
                LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.narrowTargetExprWidthAssign,
              LeanModels.Sv.narrowTargetExprWidthAssignDirect,
              LeanModels.Sv.narrowTargetExprWidthAssignL,
              LeanModels.Sv.PExpr.directDefaultWidth?,
              LeanModels.Sv.PType.defaultWidth?,
              LeanModels.Sv.declWidthFromDims?,
              LeanModels.Sv.findDeclByName,
              LeanModels.Sv.dimTableFast, List.find, List.foldl,
              LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
              LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
              LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
              LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
              LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
              LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
              LeanModels.Sv.Kernel.coreMemSignalNames,
              LeanModels.Sv.Kernel.coreMemSignalNamesList,
              LeanModels.Sv.Kernel.coreMemLhsRoot,
              LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
              ] at hroute)
            first
            | sv_seq_inst_done_finish hroute hguard $h:ident
            | have hfirst := hroute.1
            -- The first route equation can retain the two refusal matches even
            -- after the instantiation pass.  Split them before exposing the
            -- continuation bind.  Refusal branches are contradictory with the
            -- successful route and close by cases.
            all_goals (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
                LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.narrowTargetExprWidthAssign,
              LeanModels.Sv.narrowTargetExprWidthAssignDirect,
              LeanModels.Sv.narrowTargetExprWidthAssignL,
              LeanModels.Sv.PExpr.directDefaultWidth?,
              LeanModels.Sv.PType.defaultWidth?,
              LeanModels.Sv.declWidthFromDims?,
              LeanModels.Sv.findDeclByName,
              LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
              LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
              LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
              LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
              LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
              LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
              LeanModels.Sv.Kernel.coreMemSignalNames,
              LeanModels.Sv.Kernel.coreMemSignalNamesList,
              LeanModels.Sv.Kernel.coreMemLhsRoot,
              LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
              ] at hfirst)
            all_goals (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
                LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.narrowTargetExprWidthAssign,
              LeanModels.Sv.narrowTargetExprWidthAssignDirect,
              LeanModels.Sv.narrowTargetExprWidthAssignL,
              LeanModels.Sv.PExpr.directDefaultWidth?,
              LeanModels.Sv.PType.defaultWidth?,
              LeanModels.Sv.declWidthFromDims?,
              LeanModels.Sv.findDeclByName,
              LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
              LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
              LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
              LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
              LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
              LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
              LeanModels.Sv.Kernel.coreMemSignalNames,
              LeanModels.Sv.Kernel.coreMemSignalNamesList,
              LeanModels.Sv.Kernel.coreMemLhsRoot,
              LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
              ] at hfirst)
            all_goals (
              (try sv_seq_inst_pass [] at hfirst)
              (try sv_seq_arith_pass at hfirst)
              (try sv_seq_inst_pass2 [] at hfirst)
              (try sv_seq_arith_pass2 at hfirst)
              (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
                    LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
                LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
                LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
                LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
                LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
                LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
                LeanModels.Sv.narrowTargetExprWidthAssign,
                LeanModels.Sv.narrowTargetExprWidthAssignDirect,
                LeanModels.Sv.narrowTargetExprWidthAssignL,
                LeanModels.Sv.PExpr.directDefaultWidth?,
                LeanModels.Sv.PType.defaultWidth?,
                LeanModels.Sv.declWidthFromDims?,
                LeanModels.Sv.findDeclByName,
                LeanModels.Sv.dimTableFast, List.find, List.foldl] at hfirst)
              all_goals (try (split at hfirst <;>
                try simp_all (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) [
                        LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
                  LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
                  LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
                  LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
                  LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
                  LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
                  LeanModels.Sv.narrowTargetExprWidthAssign,
                  LeanModels.Sv.narrowTargetExprWidthAssignDirect,
                  LeanModels.Sv.narrowTargetExprWidthAssignL,
                  LeanModels.Sv.PExpr.directDefaultWidth?,
                  LeanModels.Sv.PType.defaultWidth?,
                  LeanModels.Sv.declWidthFromDims?,
                  LeanModels.Sv.findDeclByName,
                  LeanModels.Sv.dimTableFast, List.find, List.foldl]))
              all_goals (try (split at hfirst <;>
                try simp_all (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) [
                        LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
                  LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
                  LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
                  LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
                  LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
                  LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
                  LeanModels.Sv.narrowTargetExprWidthAssign,
                  LeanModels.Sv.narrowTargetExprWidthAssignDirect,
                  LeanModels.Sv.narrowTargetExprWidthAssignL,
                  LeanModels.Sv.PExpr.directDefaultWidth?,
                  LeanModels.Sv.PType.defaultWidth?,
                  LeanModels.Sv.declWidthFromDims?,
                  LeanModels.Sv.findDeclByName,
                  LeanModels.Sv.dimTableFast, List.find, List.foldl]))
              all_goals (try sv_seq_reject hfirst)
              all_goals (try (
                have hwidth := narrowTargetExprWidthRefusal_none_of_ok hfirst.symm
                rw [hwidth] at hfirst))
              all_goals (try sv_seq_ok_rewrite hfirst in hroute)
              all_goals (try (
                first | have hga := coreMem_guard_inj hguard | have hga := coreMem_loop_guard_inj hguard
                have hnew := hroute.2.trans hga
                replace $h:ident := hnew))
          ))))
        else
          evalTactic (← `(tactic| (
            -- The route may still expose the closed refusal match around the
            -- first bind.  Reduce that wrapper before applying the bind
            -- inversion lemma.  `rw [Res.bind_eq_ok]` is intentionally used
            -- only after this reduction, so a plain route equation is left
            -- available to the caller.
            (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
                LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.narrowTargetExprWidthAssign,
              LeanModels.Sv.narrowTargetExprWidthAssignDirect,
              LeanModels.Sv.narrowTargetExprWidthAssignL,
              LeanModels.Sv.PExpr.directDefaultWidth?,
              LeanModels.Sv.PType.defaultWidth?,
              LeanModels.Sv.declWidthFromDims?,
              LeanModels.Sv.findDeclByName,
              LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
              LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
              LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
              LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
              LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
              LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
              LeanModels.Sv.Kernel.coreMemSignalNames,
              LeanModels.Sv.Kernel.coreMemSignalNamesList,
              LeanModels.Sv.Kernel.coreMemLhsRoot,
              LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
              ] at $h:ident)
            (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
                LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.narrowTargetExprWidthAssign,
              LeanModels.Sv.narrowTargetExprWidthAssignDirect,
              LeanModels.Sv.narrowTargetExprWidthAssignL,
              LeanModels.Sv.PExpr.directDefaultWidth?,
              LeanModels.Sv.PType.defaultWidth?,
              LeanModels.Sv.declWidthFromDims?,
              LeanModels.Sv.findDeclByName,
              LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
              LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
              LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
              LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
              LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
              LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
              LeanModels.Sv.Kernel.coreMemSignalNames,
              LeanModels.Sv.Kernel.coreMemSignalNamesList,
              LeanModels.Sv.Kernel.coreMemLhsRoot,
              LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
              ] at $h:ident)
            all_goals (try simp (config := {failIfUnchanged := false}) only [LeanModels.Sv.Res.ok.injEq, reduceCtorEq] at $h:ident)
            -- A refusal guard can remain as a `match` around the first bind.
            -- Split it before applying bind inversion so the `some` branch
            -- closes against the successful `.ok` result and the `none`
            -- branch exposes the bind equation.
            all_goals (try (split at $h:ident <;> try sv_seq_reject $h:ident))
            (try (
            have hpartsB := LeanModels.Sv.Res.bind_eq_ok.mp $h:ident
            have a := hpartsB.choose
            have ha := hpartsB.choose_spec.1
            have hrest := hpartsB.choose_spec.2
            -- The first bind's input equation is already `x = .ok a`.
            -- Opening `bind_eq_ok` here is incorrect when `x` has reduced to
            -- a successful result, which is the common concrete route.
            (try simp (config := {maxSteps := 4000000, decide := true}) (disch := omega) [
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.narrowTargetExprWidthAssign,
              LeanModels.Sv.narrowTargetExprWidthAssignDirect,
              LeanModels.Sv.narrowTargetExprWidthAssignL,
              LeanModels.Sv.PExpr.directDefaultWidth?,
              LeanModels.Sv.PType.defaultWidth?,
              LeanModels.Sv.declWidthFromDims?,
              LeanModels.Sv.findDeclByName,
              LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafe,
              LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList] at ha)
            (try sv_seq_arith_pass at ha)
            (try (split at ha <;>
              try simp_all (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) [LeanModels.Sv.dimTableFast,
                List.find, List.foldl] <;>
              try omega))
            rw [← ha] at hrest
            (try simp (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) (disch := omega) [
                LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
              LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
              LeanModels.Sv.narrowTargetExprWidthAssign,
              LeanModels.Sv.narrowTargetExprWidthAssignDirect,
              LeanModels.Sv.narrowTargetExprWidthAssignL,
              LeanModels.Sv.PExpr.directDefaultWidth?,
              LeanModels.Sv.PType.defaultWidth?,
              LeanModels.Sv.declWidthFromDims?,
              LeanModels.Sv.findDeclByName,
              LeanModels.Sv.Kernel.coreMemPrimitiveInitialInputViol,
              LeanModels.Sv.Kernel.coreMemPrimitiveDerivedStartupViol,
              LeanModels.Sv.Kernel.coreMemGeneratedDeclsList,
              LeanModels.Sv.Kernel.coreMemDropGeneratedNetMarkers,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
              LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
              LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWritesExecutable,
              LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
              LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
              LeanModels.Sv.Kernel.coreMemSignalNames,
              LeanModels.Sv.Kernel.coreMemSignalNamesList,
              LeanModels.Sv.Kernel.coreMemLhsRoot,
              LeanModels.Sv.Kernel.coreMemSignalInitializerDeclName,
              LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafe,
              LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList] at hrest)
            have hga := coreMem_guard_inj hrest
            have hnew := hrest.trans hga
            have hSeqMirNormValue := hnew
            replace $h:ident := hnew)
            )
          )) )


macro "sv_seq_inst" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic =>
  `(tactic| (
    (try simp (config := {failIfUnchanged := false}) only [LeanModels.Sv.Kernel.PDesign.instantiateE2, LeanModels.Sv.Kernel.PDesign.hasImplicitProcess,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMem,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMemFrom,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMemFromGated,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMemUnchecked,
      LeanModels.Sv.PDesign.twoStateSignedWidthRefusal,
      LeanModels.Sv.PDesign.hasSignedTargetDecl,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList,
      LeanModels.Sv.Kernel.CoreMemProc.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.optCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.listCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.itemsCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.coreMemCaseMemoryWidthSafe, $ls,*] at $h:ident)
    all_goals (try (split at $h:ident <;> try sv_seq_reject_early $h:ident))
    all_goals (try sv_seq_inst_pass [$ls,*] at $h:ident)
    all_goals (try sv_seq_arith_pass at $h:ident)
    -- short of the normal form: the sized constant expressions and the conditional generate constructs (a condition,
    -- decided by the arithmetic pass, opens the chosen arm to the next round)
    -- Three bounded follow-up passes cover sized constants and conditional generate arms.
    -- A route may already be normalized, so each pass tolerates no progress.
    -- Stop as soon as the first pass has produced the normal form.  Running
    -- the sized-constant pass again on an already concrete design repeats the
    -- whole declaration and process walk and was the source of the symbolic
    -- mirror heartbeat wall.
    all_goals (first | sv_seq_inst_done $h:ident |
      (try sv_seq_inst_pass2 [$ls,*] at $h:ident; try sv_seq_arith_pass2 at $h:ident))
    all_goals (first | sv_seq_inst_done $h:ident |
      (try sv_seq_inst_pass2 [$ls,*] at $h:ident; try sv_seq_arith_pass2 at $h:ident))
    all_goals (first | sv_seq_inst_done $h:ident |
      (try sv_seq_inst_pass2 [$ls,*] at $h:ident; try sv_seq_arith_pass2 at $h:ident))
    -- Keep the successful route equation available to callers.  In particular,
    -- `cases h` would consume the equation and leave the caller's `subst h`
    -- (used by the structure proofs) with an unknown identifier.  A route that
    -- is still an existential is flattened once, while an already-normalized
    -- equation is deliberately left intact for `sv_seq_inst_done` and the
    -- caller.
    all_goals (try sv_seq_inst_done $h:ident)
    all_goals (sv_seq_inst_flatten $h:ident)
    all_goals (try sv_seq_inst_flatten $h:ident)
    all_goals (try sv_seq_inst_flatten $h:ident)
    -- Keep the terminal cleanup constructor-only.  Reopening all design
    -- definitions here repeats the expensive route evaluator and can consume
    -- the theorem heartbeat after the bind has already been normalized.
    all_goals (try (split at $h:ident <;> try sv_seq_reject_early $h:ident))
    all_goals (try simp only [LeanModels.Sv.Res.ok.injEq, reduceCtorEq] at $h:ident)
  ))

/-- Concrete-parameter instantiation.  The admission predicates are already closed at concrete arguments, so avoid
the expensive `simp` decision procedure in the first pass; the follow-up pass retains it for sized constants and
conditional generate arms. -/
macro "sv_seq_inst_fast" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic =>
  `(tactic| (
    simp (config := {failIfUnchanged := false}) only [LeanModels.Sv.Kernel.PDesign.instantiateE2, LeanModels.Sv.Kernel.PDesign.hasImplicitProcess,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMem,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMemFrom,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMemFromGated,
      LeanModels.Sv.Kernel.PDesign.instantiateCoreMemUnchecked,
      LeanModels.Sv.PDesign.twoStateSignedWidthRefusal,
      LeanModels.Sv.PDesign.hasSignedTargetDecl,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.CoreMemDesign.caseMemoryWidthsSafeList,
      LeanModels.Sv.Kernel.CoreMemProc.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.caseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.optCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.listCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.PStmt.itemsCaseMemoryWidthsSafe,
      LeanModels.Sv.Kernel.coreMemCaseMemoryWidthSafe, $ls,*] at $h:ident
    sv_seq_inst_pass_cfg false [$ls,*] at $h:ident
    (try sv_seq_arith_pass at $h:ident)
    -- Three bounded follow-up passes cover sized constants and conditional generate arms.
    -- A route may already be normalized, so each pass tolerates no progress.
    (first | sv_seq_inst_done $h:ident |
      (try sv_seq_inst_pass2 [$ls,*] at $h:ident; try sv_seq_arith_pass2 at $h:ident))
    (first | sv_seq_inst_done $h:ident |
      (try sv_seq_inst_pass2 [$ls,*] at $h:ident; try sv_seq_arith_pass2 at $h:ident))
    all_goals (try sv_seq_inst_done $h:ident)
    all_goals (sv_seq_inst_flatten $h:ident)
    all_goals (try sv_seq_inst_flatten $h:ident)
    all_goals (try sv_seq_inst_flatten $h:ident)
    all_goals (try simp only [LeanModels.Sv.Res.ok.injEq, reduceCtorEq] at $h:ident)
    -- The terminal width-refusal walk can leave one symbolic `Option.map`
    -- match after the successful route has been exposed.  Split only that
    -- remaining match and reduce its concrete list traversal.  This is kept
    -- after flattening so the route equation remains available to callers.
    all_goals (try (split at $h:ident <;>
      try simp_all (config := {maxSteps := 4000000, decide := true, failIfUnchanged := false}) [
        LeanModels.Sv.PProcess.narrowTargetExprWidthViolListFuel,
        LeanModels.Sv.PProcess.narrowTargetExprWidthViolFuel,
        LeanModels.Sv.PStmt.narrowTargetExprWidthViolListFuel,
        LeanModels.Sv.PStmt.narrowTargetExprWidthViolFuel,
        LeanModels.Sv.PStmt.narrowTargetExprWidthViolItemsFuel,
        LeanModels.Sv.GenItem.narrowTargetExprWidthViolListFuel,
        LeanModels.Sv.GenItem.narrowTargetExprWidthViolFuel,
        LeanModels.Sv.narrowTargetExprWidthAssign,
        LeanModels.Sv.narrowTargetExprWidthAssignDirect,
        LeanModels.Sv.narrowTargetExprWidthAssignL,
        LeanModels.Sv.PExpr.directDefaultWidth?,
        LeanModels.Sv.PType.defaultWidth?,
        LeanModels.Sv.declWidthFromDims?,
        LeanModels.Sv.findDeclByName,
        LeanModels.Sv.dimTableFast, List.find, List.foldl,
        beq_iff_eq]))
  ))

/-! The profile's conjuncts on a normal form (the arguments of `SeqProfile.of_B` / `SeqProfileI.of_B` after the edge
view's `rfl`), one tactic each: `sv_seq_profile`, `sv_seq_profileI` and the structure stage's diagnosis
(`SeqCycleStages.runProfile`, which names the conjunct that fails) use the same ones. -/

/-- The memories of the profile (`memOkB`). -/
macro "sv_seq_prof_mems" : tactic =>
  `(tactic| simp (config := {decide := true}) [LeanModels.Sv.Kernel.CoreMemDesign.memOkB])

/-- Distinct declaration names. -/
macro "sv_seq_prof_names" : tactic => `(tactic| simp)

/-- Every declaration 4-state (`AllFour`). -/
macro "sv_seq_prof_four" : tactic => `(tactic| simp [LeanModels.Sv.Kernel.AllFour])

/-- No resolved net (`resolvedNets = []`). -/
macro "sv_seq_prof_resolved" : tactic => `(tactic| simp [LeanModels.Sv.Kernel.coreMemResolvedNetNames])

/-- Every process in the single-clock profile (`procsOkFrom`); a loop's trip count (the header's value list in closed
form, `Loop2.forValues2_slt`/`_sle`) is bounded by the route's statement fuel by `omega` from the hypotheses in
context. -/
macro "sv_seq_prof_procs" : tactic =>
  `(tactic| (simp (config := {maxSteps := 4000000, decide := true}) [LeanModels.Sv.Kernel.CoreMemDesign.procsOkFrom,
      LeanModels.Sv.Kernel.CoreMemDesign.procOkB, LeanModels.Sv.Kernel.coreMemEventEdge?, LeanModels.Sv.Kernel.CoreMemEvent.clockEdge?,
      LeanModels.Sv.PStmt.edgeOkB, LeanModels.Sv.PStmt.optEdgeOkB,
      LeanModels.Sv.Kernel.CoreMemDesign.combBodyB,
      LeanModels.Sv.Kernel.CoreMemDesign.combOptBodyB,
      LeanModels.Sv.Kernel.CoreMemDesign.combBodyListB,
      LeanModels.Sv.Kernel.CoreMemDesign.combCaseItemsB,
      LeanModels.Sv.Kernel.CoreMemDesign.combTargetB,
      LeanModels.Sv.Kernel.CoreMemDesign.combExprB,
      LeanModels.Sv.PLhs.hasCall, LeanModels.Sv.PLhs.hasCallList,
      LeanModels.Sv.PStmt.listEdgeOkB, LeanModels.Sv.PStmt.itemsEdgeOkB, LeanModels.Sv.PStmt.need,
      LeanModels.Sv.PStmt.optNeed, LeanModels.Sv.PStmt.listNeed, LeanModels.Sv.PStmt.itemsNeed,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryRead, LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryReadList,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCall,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCallList, LeanModels.Sv.Kernel.CoreMemDesign.scalarWidth?,
      LeanModels.Sv.Kernel.Elab.resolve, LeanModels.Sv.Kernel.resolveAux, LeanModels.Sv.Kernel.Elab.declOf,
      LeanModels.Sv.PStmt.loopBodyB, LeanModels.Sv.PStmt.optLoopBodyB, LeanModels.Sv.PStmt.listLoopBodyB,
      LeanModels.Sv.PStmt.itemsLoopBodyB, LeanModels.Sv.Kernel.loopTrips, LeanModels.Sv.Loop2.forValues2_slt,
      LeanModels.Sv.Loop2.forValues2_sle,
      LeanModels.Sv.Loop2.forValues2_slt_nval, LeanModels.Sv.Loop2.forValues2_sle_nval,
      LeanModels.Sv.Loop2.forValues2_slt_nval_add, LeanModels.Sv.Loop2.forValues2_sle_nval_add,
      LeanModels.Sv.Loop2.forValues2_slt_add, LeanModels.Sv.Loop2.forValues2_sle_add, LeanModels.Sv.Loop2.nvalOf, LeanModels.Sv.Loop2.nvalInt, LeanModels.Sv.Loop2.envVal, LeanModels.Sv.intRange_length, List.lookup]
    <;> omega))

/-- Every process in the instant profile (`procsOkIFrom`). -/
macro "sv_seq_prof_procsI" : tactic =>
  `(tactic| (
    -- Split the process list before expanding each process.  A single simp
    -- context repeats the expensive process-body walk at every list spine,
    -- which can hit the deterministic step limit even when each process
    -- closes independently.
    simp only [LeanModels.Sv.Kernel.CoreMemDesign.procsOkIFrom, Bool.and_eq_true]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | rfl
      | (set_option maxHeartbeats 2000000 in
        simp (config := {decide := true, failIfUnchanged := false}) [
      LeanModels.Sv.Kernel.CoreMemDesign.procOkIB, LeanModels.Sv.Kernel.coreMemEventEdge?, LeanModels.Sv.Kernel.CoreMemEvent.clockEdge?,
      LeanModels.Sv.PStmt.edgeOkB, LeanModels.Sv.PStmt.optEdgeOkB,
      LeanModels.Sv.Kernel.CoreMemDesign.combBodyB,
      LeanModels.Sv.Kernel.CoreMemDesign.combOptBodyB,
      LeanModels.Sv.Kernel.CoreMemDesign.combBodyListB,
      LeanModels.Sv.Kernel.CoreMemDesign.combCaseItemsB,
      LeanModels.Sv.Kernel.CoreMemDesign.combTargetB,
      LeanModels.Sv.Kernel.CoreMemDesign.combExprB,
      LeanModels.Sv.PLhs.hasCall, LeanModels.Sv.PLhs.hasCallList,
      LeanModels.Sv.PStmt.listEdgeOkB, LeanModels.Sv.PStmt.itemsEdgeOkB, LeanModels.Sv.PStmt.need,
      LeanModels.Sv.PStmt.optNeed, LeanModels.Sv.PStmt.listNeed, LeanModels.Sv.PStmt.itemsNeed,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryRead, LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryReadList,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCall,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCallList, LeanModels.Sv.Kernel.CoreMemDesign.scalarWidth?,
      LeanModels.Sv.Kernel.Elab.resolve, LeanModels.Sv.Kernel.resolveAux, LeanModels.Sv.Kernel.Elab.declOf,
      LeanModels.Sv.PStmt.loopBodyB, LeanModels.Sv.PStmt.optLoopBodyB, LeanModels.Sv.PStmt.listLoopBodyB,
      LeanModels.Sv.PStmt.itemsLoopBodyB, LeanModels.Sv.Kernel.loopTrips,
      LeanModels.Sv.Loop2.forValues2_slt, LeanModels.Sv.Loop2.forValues2_sle,
      LeanModels.Sv.Loop2.forValues2_slt_nval, LeanModels.Sv.Loop2.forValues2_sle_nval,
      LeanModels.Sv.Loop2.forValues2_slt_nval_add, LeanModels.Sv.Loop2.forValues2_sle_nval_add,
      LeanModels.Sv.Loop2.forValues2_slt_add, LeanModels.Sv.Loop2.forValues2_sle_add, LeanModels.Sv.Loop2.nvalOf, LeanModels.Sv.Loop2.nvalInt, LeanModels.Sv.Loop2.envVal, LeanModels.Sv.intRange_length, List.lookup])
    <;> omega))

/-- **`sv_seq_profile`**: the clocked profile of a normal form, decided by `simp` (any number of processes). -/
macro "sv_seq_profile" : tactic =>
  `(tactic| exact LeanModels.Sv.Kernel.CoreMemDesign.SeqProfile.of_B (by sv_seq_prof_mems) rfl
      (by sv_seq_prof_names) (by sv_seq_prof_four) (by sv_seq_prof_resolved) (by sv_seq_prof_procs))

/-- **`sv_seq_profileI`**: the instant profile (any clocks, either edge) of a normal form, decided by `simp`. -/
macro "sv_seq_profileI" : tactic =>
  `(tactic| exact LeanModels.Sv.Kernel.CoreMemDesign.SeqProfileI.of_B (by sv_seq_prof_mems) rfl
      (by sv_seq_prof_names) (by sv_seq_prof_four) (by sv_seq_prof_resolved) (by sv_seq_prof_procsI))

/-- **`sv_seq_obligations`**: the obligations of the clocked profile (`seqOblB`) on a normal form, decided by `simp`
(the topological order on the compiled expressions: `instExpr2` evaluated, `Expr2.idents` read). -/
macro "sv_seq_obligations" : tactic =>
  `(tactic| simp (config := {maxSteps := 4000000, decide := true}) [LeanModels.Sv.Kernel.CoreMemDesign.seqOblB,
      LeanModels.Sv.Kernel.CoreMemDesign.seqOblI, LeanModels.Sv.Kernel.CoreMemDesign.oblInputsUndriven,
      LeanModels.Sv.Kernel.CoreMemDesign.hasComb,
      LeanModels.Sv.Kernel.CoreMemDesign.oblSources, LeanModels.Sv.Kernel.CoreMemDesign.oblNoSourceRead,
      LeanModels.Sv.Kernel.CoreMemProc.sourceReadOk, LeanModels.Sv.Kernel.CoreMemDesign.sources,
      LeanModels.Sv.Kernel.CoreMemDesign.events, LeanModels.Sv.Kernel.CoreMemProc.events,
      LeanModels.Sv.Kernel.coreMemEventEdge?, LeanModels.Sv.Kernel.CoreMemEvent.clockEdge?,
      LeanModels.Sv.Kernel.CoreMemEdge.events, LeanModels.Sv.Kernel.CoreMemEdge.clockEvent,
      LeanModels.Sv.Kernel.CoreMemEdge.resetEvent?, LeanModels.Sv.Kernel.CoreMemDesign.inputPorts,
      LeanModels.Sv.Kernel.CoreMemDesign.driven, LeanModels.Sv.Kernel.CoreMemDesign.inputNamesL,
      LeanModels.Sv.Kernel.CoreMemDesign.oblDrivers, LeanModels.Sv.Kernel.CoreMemDesign.oblNoInputWrite,
      LeanModels.Sv.Kernel.CoreMemDesign.oblNoClockRead, LeanModels.Sv.Kernel.CoreMemDesign.oblReset,
      LeanModels.Sv.Kernel.CoreMemDesign.oblEdgeOrder, LeanModels.Sv.Kernel.CoreMemDesign.oblConverted,
      LeanModels.Sv.Kernel.CoreMemDesign.oblClockInput,
      LeanModels.Sv.Kernel.CoreMemDesign.regionOrderGuard,
      LeanModels.Sv.Kernel.coreMemBlockingDerivedClockViol,
      LeanModels.Sv.Kernel.coreMemBlockingClockTargets,
      LeanModels.Sv.Kernel.coreMemBlockingClockTargetsStep,
      LeanModels.Sv.Kernel.coreMemProcBlockingWrites,
      LeanModels.Sv.Kernel.coreMemStmtBlockingWrites,
      LeanModels.Sv.Kernel.coreMemStmtBlockingWritesList,
      LeanModels.Sv.Kernel.coreMemCaseBlockingWrites,
      LeanModels.Sv.Kernel.coreMemPProcessEdgeSources,
      LeanModels.Sv.Kernel.coreMemSignalNames,
      LeanModels.Sv.Kernel.coreMemSignalNamesList,
      LeanModels.Sv.Kernel.CoreMemProc.targets, LeanModels.Sv.Kernel.CoreMemProc.reads,
      LeanModels.Sv.Kernel.CoreMemProc.reset?, LeanModels.Sv.Kernel.CoreMemProc.blocking,
      LeanModels.Sv.Kernel.CoreMemProc.isEdge, LeanModels.Sv.Kernel.CoreMemProc.nbaWholeP,
      LeanModels.Sv.PStmt.nbaWhole, LeanModels.Sv.PStmt.optNbaWhole, LeanModels.Sv.PStmt.listNbaWhole,
      LeanModels.Sv.PStmt.itemsNbaWhole, LeanModels.Sv.Kernel.CoreMemDesign.topoC,
      LeanModels.Sv.Kernel.CoreMemDesign.topoFrom, LeanModels.Sv.Kernel.assignTargets,
      List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop,
      LeanModels.Sv.Kernel.CoreMemDesign.compileAssigns, LeanModels.Sv.Expr2.idents, LeanModels.Sv.Expr2.listIdents,
      LeanModels.Sv.Expr2.idents_ite, LeanModels.Sv.intLit2_eq,
      LeanModels.Sv.PExpr.sigNames, LeanModels.Sv.PExpr.sigNamesList, LeanModels.Sv.PLhs.baseNames,
      LeanModels.Sv.PLhs.baseNamesList, LeanModels.Sv.PLhs.indexNames, LeanModels.Sv.PLhs.indexNamesList,
      LeanModels.Sv.PStmt.writes, LeanModels.Sv.PStmt.optWrites, LeanModels.Sv.PStmt.listWrites,
      LeanModels.Sv.PStmt.itemsWrites, LeanModels.Sv.PStmt.hasBlocking, LeanModels.Sv.PStmt.optHasBlocking,
      LeanModels.Sv.PStmt.listHasBlocking, LeanModels.Sv.PStmt.itemsHasBlocking,
      LeanModels.Sv.PStmt.readNames, LeanModels.Sv.PStmt.optReadNames, LeanModels.Sv.PStmt.listReadNames,
      LeanModels.Sv.PStmt.itemsReadNames,
      LeanModels.Sv.Kernel.CoreMemProc.unconverted, LeanModels.Sv.PExpr.unconverted, LeanModels.Sv.PExpr.unconvertedList,
      LeanModels.Sv.PStmt.unconverted, LeanModels.Sv.PStmt.optUnconverted, LeanModels.Sv.PStmt.listUnconverted,
      LeanModels.Sv.PStmt.itemsUnconverted, LeanModels.Sv.Kernel.CoreMemDesign.scalarWidth?,
      LeanModels.Sv.Kernel.CoreMemDesign.readsV, LeanModels.Sv.Kernel.CoreMemDesign.readsIdxV,
      LeanModels.Sv.Kernel.CoreMemDesign.readsListV, LeanModels.Sv.Kernel.CoreMemDesign.memDecl?,
      LeanModels.Sv.Kernel.CoreMemDesign.widthsOf, LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryRead,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryReadList,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCall,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCallList,
      LeanModels.Sv.Kernel.Elab.resolve, LeanModels.Sv.Kernel.resolveAux, LeanModels.Sv.Kernel.Elab.declOf,
      LeanModels.Sv.instExpr2, LeanModels.Sv.dynPartPlan, LeanModels.Sv.evalInt,
      LeanModels.Sv.arrayPartRead, LeanModels.Sv.arrayPartGeom, LeanModels.Sv.arrayDims,
      LeanModels.Sv.walkIndices, LeanModels.Sv.partLabels, LeanModels.Sv.labelOffset, LeanModels.Sv.dimsStride,
      LeanModels.Sv.dimCount, List.lookup, LeanModels.Sv.ctxOpWidth2, LeanModels.Sv.rigidMax2,
      LeanModels.Sv.selfWidth2, LeanModels.Sv.fitExpr2, LeanModels.Sv.fitAssignExpr2, LeanModels.Sv.rigidExpr,
      LeanModels.Sv.signedArithmeticWidening, LeanModels.Sv.PExpr.signedWidthSensitive,
      LeanModels.Sv.PExpr.ctxPropagates, LeanModels.Sv.PExpr.constLeaf, LeanModels.Sv.PExpr.negGenvarWidened,
      LeanModels.Sv.PExpr.signedCast, LeanModels.Sv.Kernel.seqE_except_ok_bind,
      LeanModels.Sv.Kernel.seqE_except_pure] <;>
      (try split) <;>
      (try simp [LeanModels.Sv.Expr2.idents]))

/-! The memory-aware variant keeps the same normalization set but exposes
`seqOblIM` and its semantic edge-order certificate. -/
macro "sv_seq_obligationsIM" : tactic =>
  `(tactic| simp (config := {maxSteps := 4000000, decide := true}) [
      LeanModels.Sv.Kernel.CoreMemDesign.seqOblIM,
      LeanModels.Sv.Kernel.CoreMemDesign.seqOblI,
      LeanModels.Sv.Kernel.CoreMemDesign.oblEdgeOrderMemory,
      LeanModels.Sv.Kernel.CoreMemDesign.oblInputsUndriven,
      LeanModels.Sv.Kernel.CoreMemDesign.oblSources,
      LeanModels.Sv.Kernel.CoreMemDesign.oblNoSourceRead,
      LeanModels.Sv.Kernel.CoreMemProc.sourceReadOk,
      LeanModels.Sv.Kernel.CoreMemDesign.sources,
      LeanModels.Sv.Kernel.CoreMemDesign.events,
      LeanModels.Sv.Kernel.CoreMemProc.events,
      LeanModels.Sv.Kernel.coreMemEventEdge?,
      LeanModels.Sv.Kernel.CoreMemEvent.clockEdge?,
      LeanModels.Sv.Kernel.CoreMemEdge.events,
      LeanModels.Sv.Kernel.CoreMemEdge.clockEvent,
      LeanModels.Sv.Kernel.CoreMemEdge.resetEvent?,
      LeanModels.Sv.Kernel.CoreMemDesign.inputPorts,
      LeanModels.Sv.Kernel.CoreMemDesign.driven,
      LeanModels.Sv.Kernel.CoreMemDesign.inputNamesL,
      LeanModels.Sv.Kernel.CoreMemDesign.oblDrivers,
      LeanModels.Sv.Kernel.CoreMemDesign.oblConverted,
      LeanModels.Sv.Kernel.CoreMemDesign.topoC,
      LeanModels.Sv.Kernel.CoreMemDesign.topoFrom,
      LeanModels.Sv.Kernel.assignTargets,
      LeanModels.Sv.Kernel.CoreMemDesign.compileAssigns,
      LeanModels.Sv.Expr2.idents,
      LeanModels.Sv.Expr2.listIdents,
      LeanModels.Sv.Expr2.idents_ite,
      LeanModels.Sv.intLit2_eq,
      LeanModels.Sv.PExpr.sigNames,
      LeanModels.Sv.PExpr.sigNamesList,
      LeanModels.Sv.PLhs.baseNames,
      LeanModels.Sv.PLhs.baseNamesList,
      LeanModels.Sv.PLhs.indexNames,
      LeanModels.Sv.PLhs.indexNamesList,
      LeanModels.Sv.PStmt.writes,
      LeanModels.Sv.PStmt.optWrites,
      LeanModels.Sv.PStmt.listWrites,
      LeanModels.Sv.PStmt.itemsWrites,
      LeanModels.Sv.Kernel.CoreMemProc.unconverted,
      LeanModels.Sv.PExpr.unconverted,
      LeanModels.Sv.PExpr.unconvertedList,
      LeanModels.Sv.PStmt.unconverted,
      LeanModels.Sv.PStmt.optUnconverted,
      LeanModels.Sv.PStmt.listUnconverted,
      LeanModels.Sv.PStmt.itemsUnconverted,
      LeanModels.Sv.Kernel.CoreMemDesign.scalarWidth?,
      LeanModels.Sv.Kernel.CoreMemDesign.readsV,
      LeanModels.Sv.Kernel.CoreMemDesign.readsIdxV,
      LeanModels.Sv.Kernel.CoreMemDesign.readsListV,
      LeanModels.Sv.Kernel.CoreMemDesign.memDecl?,
      LeanModels.Sv.Kernel.CoreMemDesign.widthsOf,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryRead,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryReadList,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCall,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCallList,
      LeanModels.Sv.Kernel.Elab.resolve,
      LeanModels.Sv.Kernel.resolveAux,
      LeanModels.Sv.Kernel.Elab.declOf,
      LeanModels.Sv.instExpr2,
      LeanModels.Sv.evalInt,
      LeanModels.Sv.Kernel.seqE_except_ok_bind,
      LeanModels.Sv.Kernel.seqE_except_pure] <;>
      (try split) <;>
      (try simp [LeanModels.Sv.Expr2.idents]))

/-- **`sv_seq_ports`**: the ports of a normal form. -/
macro "sv_seq_ports" : tactic =>
  `(tactic| simp [LeanModels.Sv.Kernel.CoreMemDesign.inputPorts, LeanModels.Sv.Kernel.CoreMemDesign.outputPorts])

/-- The evaluation pass of a cycle at a side-condition search depth: the view functions and the route's evaluator
unfolded. -/
macro "sv_seq_eval_pass_at " d:num " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : conv =>
  `(conv| simp (config := {maxSteps := 4000000, decide := true, maxDischargeDepth := $d})
      [-LeanModels.Sv.Res.bind_eq_ok,
      LeanModels.Sv.Kernel.CoreMemDesign.cycleV, LeanModels.Sv.Kernel.CoreMemDesign.cycleMV_slots,
      LeanModels.Sv.Kernel.CoreMemDesign.slotV,
      LeanModels.Sv.Kernel.CoreMemDesign.settleV, LeanModels.Sv.Kernel.CoreMemDesign.settleRaw,
      LeanModels.Sv.Kernel.CoreMemDesign.matV, LeanModels.Sv.Kernel.CoreMemDesign.edgesV,
      LeanModels.Sv.Kernel.coreMemEventEdge?, LeanModels.Sv.Kernel.CoreMemEvent.clockEdge?,
      LeanModels.Sv.Kernel.CoreMemEdge.fires, LeanModels.Sv.Kernel.CoreMemDesign.execV,
      LeanModels.Sv.Kernel.CoreMemDesign.execListV, LeanModels.Sv.Kernel.CoreMemDesign.execOptV,
      LeanModels.Sv.Kernel.CoreMemDesign.execItemsV, LeanModels.Sv.Kernel.CoreMemDesign.caseHitsV,
      LeanModels.Sv.Kernel.CoreMemDesign.hasComb,
      LeanModels.Sv.Kernel.CoreMemDesign.setV, LeanModels.Sv.Kernel.CoreMemDesign.writeLhsV,
      LeanModels.Sv.caseHit, LeanModels.Sv.Kernel.caseClaimOk, LeanModels.Sv.Kernel.scalarNbaWindows,
      LeanModels.Sv.Kernel.scalarNbaWindows.go, LeanModels.Sv.resolveConcatLhs2, LeanModels.Sv.resolveLhs2,
      LeanModels.Sv.writeConcatLhs2, LeanModels.Sv.writeConcatLhs2.go,
      LeanModels.Sv.Kernel.CoreMemDesign.scalarLhs2, LeanModels.Sv.instLhs2, LeanModels.Sv.instLhsLeaf2,
      LeanModels.Sv.Kernel.CoreMemDesign.evalV, LeanModels.Sv.Kernel.CoreMemDesign.evalListV,
      LeanModels.Sv.Kernel.CoreMemDesign.evalIdxV, LeanModels.Sv.Kernel.CoreMemDesign.evalScalarV,
      LeanModels.Sv.Kernel.CoreMemDesign.widthsOf, LeanModels.Sv.Kernel.CoreMemDesign.scalarTarget,
      LeanModels.Sv.Kernel.CoreMemDesign.scalarWidth?, LeanModels.Sv.Kernel.Elab.resolve,
      LeanModels.Sv.Kernel.resolveAux, LeanModels.Sv.Kernel.Elab.declOf, LeanModels.Sv.applyInputs2,
      LeanModels.Sv.Kernel.Elab.toDesign2, LeanModels.Sv.Kernel.lowEntry, LeanModels.Sv.Kernel.highEntry,
      LeanModels.Sv.dimTableFast,
      LeanModels.Sv.PType.width_packed_cons, LeanModels.Sv.PType.width_packed_nil,
      LeanModels.Sv.PDim.width, LeanModels.Sv.evalDims,
      LeanModels.Sv.Kernel.seqE_commit_nil, LeanModels.Sv.Kernel.seqE_commit_cons, LeanModels.Sv.Kernel.Val.ofLVec, LeanModels.Sv.Kernel.VType.ofDecl,
      LeanModels.Sv.Kernel.VType.conv, LeanModels.Sv.Kernel.declFallback, LeanModels.Sv.Res.ok_bind,
      LeanModels.Sv.Kernel.seqE_except_ok_bind, LeanModels.Sv.SvState.lookup, LeanModels.Sv.SvState.set,
      LeanModels.Sv.readSignal, LeanModels.Sv.SvState.bit0, LeanModels.Sv.evalPure2_ident,
      LeanModels.Sv.evalPure2_slice, LeanModels.Sv.instExpr2, LeanModels.Sv.dynPartPlan, LeanModels.Sv.evalInt,
      LeanModels.Sv.arrayPartRead, LeanModels.Sv.arrayPartGeom, LeanModels.Sv.arrayDims,
      LeanModels.Sv.walkIndices, LeanModels.Sv.partLabels, LeanModels.Sv.labelOffset, LeanModels.Sv.dimsStride,
      LeanModels.Sv.dimCount, List.lookup, LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryRead,
      LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryReadList,
      LeanModels.Sv.Kernel.coreMemBranchDecls, LeanModels.Sv.Kernel.coreMemMemoryAliases,
      LeanModels.Sv.Kernel.coreMemHasFlatCellRead, LeanModels.Sv.Kernel.coreMemHasFlatCellReadList,
      LeanModels.Sv.Kernel.coreMemHasFlatCellReadPath, LeanModels.Sv.Kernel.seqE_isPosedge_l0,
      LeanModels.Sv.Kernel.seqE_bit0_zero, LeanModels.Sv.Kernel.seqE_bit0_one,
      LeanModels.Sv.Kernel.seqE_resizeU_resizeU, LeanModels.Sv.Kernel.seqE_resizeU_l0,
      LeanModels.Sv.Kernel.seqE_resizeU_l1, LeanModels.Sv.LVec.resizeU_of_width,
      LeanModels.Sv.Kernel.seqE_width_bit, LeanModels.Sv.ctxOpWidth2, LeanModels.Sv.rigidMax2,
      LeanModels.Sv.selfWidth2, LeanModels.Sv.fitExpr2, LeanModels.Sv.fitAssignExpr2, LeanModels.Sv.rigidExpr,
      LeanModels.Sv.signedArithmeticWidening, LeanModels.Sv.PExpr.signedWidthSensitive,
      LeanModels.Sv.PExpr.ctxPropagates, LeanModels.Sv.PExpr.constLeaf, LeanModels.Sv.PExpr.negGenvarWidened,
      LeanModels.Sv.PExpr.indexSigned, LeanModels.Sv.PExpr.assignmentSigned?,
      LeanModels.Sv.PExpr.signedCast, LeanModels.Sv.Kernel.seqE_ite_ok, LeanModels.Sv.Kernel.seqE_ite_pair,
      LeanModels.Sv.Kernel.seqE_ite_cons, LeanModels.Sv.Kernel.seqE_commit_ite, LeanModels.Sv.Kernel.seqE_append_ite,
      LeanModels.Sv.Kernel.seqE_ite_append, LeanModels.Sv.Kernel.seqE_ite_fst, LeanModels.Sv.Kernel.seqE_ite_snd,
      LeanModels.Sv.Kernel.seqE_resizeU_ite, LeanModels.Sv.Kernel.seqE_width_ite,
      LeanModels.Sv.Kernel.seqE_insertAt_zero, LeanModels.Sv.Kernel.seqE_width_lit,
      LeanModels.Sv.Kernel.seqE_replVec_bit, LeanModels.Sv.LVec.replicate_l0, LeanModels.Sv.LVec.replicate_l1,
      LeanModels.Sv.LVec.width_replicate,
      LeanModels.Sv.Kernel.seqE_width_add, LeanModels.Sv.Kernel.CoreMemDesign.cycleMV,
      LeanModels.Sv.Kernel.CoreMemDesign.dataV, LeanModels.Sv.Kernel.CoreMemDesign.tick,
      LeanModels.Sv.Kernel.Instant.row, LeanModels.Sv.Kernel.Instant.rise, LeanModels.Sv.Kernel.Instant.fall,
      LeanModels.Sv.Kernel.CoreMemDesign.memDecl?, List.find?, LeanModels.Sv.Kernel.CoreMemDecl.readV,
      LeanModels.Sv.Kernel.CoreMemDecl.issueV, LeanModels.Sv.Kernel.memNone, LeanModels.Sv.Kernel.commitMemV_nil,
      LeanModels.Sv.Kernel.commitMemV_memIss, LeanModels.Sv.Kernel.seqE_commitMemV_memIss,
      LeanModels.Sv.Kernel.seqE_commitMemV_ite, LeanModels.Sv.Kernel.seqE_memRd_ite,
      LeanModels.Sv.Kernel.seqE_memIss_ite, LeanModels.Sv.Kernel.memRd_memWrite,
      LeanModels.Sv.Kernel.MemShape.convert, LeanModels.Sv.Kernel.seqE_memRd_width,
      -LeanModels.Sv.evalPure2_index, LeanModels.Sv.Kernel.seqE_evalPure2_index,
      LeanModels.Sv.Kernel.seqE_resolveLhs2_index, LeanModels.Sv.evalExpr2_eq_evalPure2, LeanModels.Sv.Expr2.size,
      LeanModels.Sv.instIndex2,
      LeanModels.Sv.PStmt.loopBodyB, LeanModels.Sv.PStmt.optLoopBodyB, LeanModels.Sv.PStmt.listLoopBodyB,
      LeanModels.Sv.PStmt.itemsLoopBodyB, LeanModels.Sv.Loop2.forValues2_slt, LeanModels.Sv.Loop2.forValues2_sle,
      LeanModels.Sv.Loop2.forValues2_slt_nval, LeanModels.Sv.Loop2.forValues2_sle_nval,
      LeanModels.Sv.Loop2.forValues2_slt_nval_add, LeanModels.Sv.Loop2.forValues2_sle_nval_add,
      LeanModels.Sv.Loop2.forValues2_slt_add, LeanModels.Sv.Loop2.forValues2_sle_add, LeanModels.Sv.Loop2.nvalOf, LeanModels.Sv.Loop2.nvalInt,
      LeanModels.Sv.Loop2.envVal, LeanModels.Sv.IEnv.bindVal, LeanModels.Sv.Kernel.execLoopV_ok,
      LeanModels.Sv.Kernel.seqE_flatMap_nil,
      LeanModels.Sv.Kernel.commitMemV_flatMap_memIss, LeanModels.Sv.Kernel.commitMemV_flatMap_memIss_append,
      $ls,*])

/-- The evaluation pass of a cycle: the view functions and the route's evaluator unfolded. -/
macro "sv_seq_eval_pass" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : conv =>
  `(conv| sv_seq_eval_pass_at 2 [$ls,*])

open Lean Elab Tactic Conv in
/-- Succeeds when the term under `conv` holds a loop's write equation (`memWriteL`): the pass below runs only then, so
a cycle without a loop costs what it did. -/
elab "sv_seq_has_loop" : conv => do
  let lhs ← instantiateMVars (← getLhs)
  unless (lhs.find? (·.isConstOf ``LeanModels.Sv.Kernel.memWriteL)).isSome do
    throwError "sv_seq_cycle: no loop write equation in the cycle"

/-- The pass after a loop's write equation: a read of a memory a loop wrote (`memRd (memWriteL …)`) is of the element
width, from the width facts given; that needs a deeper side-condition search than the evaluation pass's (the widths of
the written memory, of the memory before it, of each written value). -/
macro "sv_seq_eval_loop" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : conv =>
  `(conv| (sv_seq_has_loop
           sv_seq_eval_pass_at 6 [$ls,*, LeanModels.Sv.Kernel.seqE_resizeU_memRd_memWriteL,
             LeanModels.Sv.Kernel.seqE_memWriteL_width, LeanModels.Sv.Kernel.seqE_memWrite_width, implies_true]))

/-- The arithmetic pass of a cycle: conditions and bounds on the parameters, by `omega`. -/
macro "sv_seq_eval_arith" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : conv =>
  `(conv| simp (disch := omega) only [if_pos, if_neg, Nat.max_eq_left, Nat.max_eq_right, Int.min_eq_left,
      Int.min_eq_right, Int.max_eq_left,
      Int.max_eq_right, LeanModels.Sv.CombView.canonInt32_of_bounds,
      LeanModels.Sv.Kernel.seqE_canonU32_of_bounds, LeanModels.Sv.Kernel.seqE_convertU32_of_bounds,
      LeanModels.Sv.Kernel.seqE_wclog, LeanModels.Sv.Kernel.seqE_wclog1,
      LeanModels.Sv.Kernel.seqE_natAbs_sub_one_add_one, LeanModels.Sv.Kernel.seqE_natAbs_sub_one,
      LeanModels.Sv.Kernel.seqE_natAbs_add_sub_one_add_one,
      LeanModels.Sv.Kernel.seqK_eqLogical_u32_sub_one_zero_condTrue, Nat.sub_add_cancel, $ls,*])

/-- **`sv_seq_cycle h : E.cycleV clk v d using hE [facts]`**: `h : E.cycleV clk v d = <the computed pre and post
views>`, where `hE : <normal form> = E` comes from `sv_seq_inst`. -/
macro "sv_seq_cycle " h:ident " : " t:term " using " hE:ident " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    have $h := (rfl : $t = $t)
    conv at $h:ident =>
      rhs
      rw [← $hE:ident]
      try sv_seq_eval_pass [$ls,*]
      try sv_seq_eval_arith [$ls,*]
      try sv_seq_eval_pass [$ls,*]
      try sv_seq_eval_arith [$ls,*]
      try sv_seq_eval_pass [$ls,*]
      try sv_seq_eval_arith [$ls,*]
      try sv_seq_eval_pass [$ls,*]
      try sv_seq_eval_arith [$ls,*]
      try sv_seq_eval_loop [$ls,*]))
