import LeanModels.SoftFloat.RoundWithAccuracy
namespace LeanModels.SoftFloat
open Float.Model
open Float.Model.UnpackedFloat (Sign)

private theorem dyadic_add_same (a b g : Int) :
    Q.Eq (Q.dyadic a g + Q.dyadic b g) (Q.dyadic (a+b) g) := by
  change ((Q.dyadic a g).num * ((Q.dyadic b g).den:Int) +
      (Q.dyadic b g).num * ((Q.dyadic a g).den:Int)) *
      ((Q.dyadic (a+b) g).den:Int) =
    (Q.dyadic (a+b) g).num * (((Q.dyadic a g).den * (Q.dyadic b g).den : Nat):Int)
  by_cases h : 0 ≤ g
  · simp [Q.dyadic, h]
    rw [← Int.add_mul]
  · simp [Q.dyadic, h]
    rw [← Int.add_mul, Int.mul_assoc]

private theorem dyadic_align (s : Sign) (m : Nat) (e g : Int) (hge : g ≤ e) :
    Q.Eq (Q.dyadic (s.apply (m : Int)) e)
      (Q.dyadic (s.apply (m <<< (e-g).toNat) : Int) g) := by
  have h := dyadic_at_lower (s.apply (m : Int)) e g hge
  cases s with
  | positive => simpa [Nat.shiftLeft_eq, Sign.apply] using h
  | negative => simpa [Nat.shiftLeft_eq, Sign.apply, Int.neg_mul] using h

 theorem positive_round_full (fmt : Format) (m : Nat) (e : Int) (q : Q)
    (hm : 0 < m)
    (hq : valQ (UnpackedFloat.round fmt .positive m e) = some q) :
    IsNearest fmt (Q.dyadic (m : Int) e) q (TieEven fmt) := by
  let t := fmt.targetExponent (totalExponent m e)
  let k := (e - t).toNat
  have hm' : 0 < m <<< k := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_pos hm (Nat.pow_pos (by decide))
  have hq' : valQ (UnpackedFloat.roundWithAccuracy fmt .positive (m <<< k) (e - k) .exact) = some q := by
    simpa [UnpackedFloat.round, UnpackedFloat.decreaseExponent, t, k] using hq
  have hn := positive_round_isNearest fmt (m <<< k) (e-k) q hm' hq'
  have hk : (e - (e-(k:Int))).toNat = k := by
    have hk0 : 0 ≤ (k:Int) := by omega
    rw [show e - (e-(k:Int)) = (k:Int) by omega]
    omega
  have hmul : ((m <<< k : Nat) : Int) = (m:Int) * 2^k := by
    simp [Nat.shiftLeft_eq]
  have heq : Q.Eq (Q.dyadic (m <<< k : Int) (e-k)) (Q.dyadic (m:Int) e) := by
    by_cases hte : t ≤ e
    · have hlow := dyadic_at_lower (m:Int) e (e-(k:Int)) (by
        dsimp [k]
        rw [Int.toNat_of_nonneg (by omega)]
        omega)
      rw [show e - (e-(k:Int)) = (k:Int) by omega] at hlow
      exact Qeq_symm (by simpa [hmul] using hlow)
    · have hk0 : k = 0 := by
        dsimp [k]
        rw [Int.toNat_of_nonpos (by omega)]
      rw [hk0]
      simp [Nat.shiftLeft_eq, Q.Eq]
  exact isNearest_congr fmt heq (by unfold Q.Eq; rfl) hn

 theorem negative_round_full (fmt : Format) (m : Nat) (e : Int) (q : Q)
    (hm : 0 < m)
    (hq : valQ (UnpackedFloat.round fmt .negative m e) = some q) :
    IsNearest fmt (Q.dyadic (-(m : Int)) e) q (TieEven fmt) := by
  let t := fmt.targetExponent (totalExponent m e)
  let k := (e - t).toNat
  have hm' : 0 < m <<< k := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_pos hm (Nat.pow_pos (by decide))
  have hq' : valQ (UnpackedFloat.roundWithAccuracy fmt .negative (m <<< k) (e - k) .exact) = some q := by
    simpa [UnpackedFloat.round, UnpackedFloat.decreaseExponent, t, k] using hq
  obtain ⟨qp, hqp, hqneg⟩ := roundWithAccuracy_negative_valQ fmt (m <<< k) (e-k) q hq'
  have hp := positive_round_isNearest fmt (m <<< k) (e-k) qp hm' hqp
  have hn := isNearest_neg fmt (Q.dyadic ((m <<< k : Nat) : Int) (e-k)) qp hp
  have hk : (e - (e-(k:Int))).toNat = k := by
    have hk0 : 0 ≤ (k:Int) := by omega
    rw [show e - (e-(k:Int)) = (k:Int) by omega]
    omega
  have hmul : ((m <<< k : Nat) : Int) = (m:Int) * 2^k := by
    simp [Nat.shiftLeft_eq]
  have heq : Q.Eq (Q.dyadic (-((m <<< k : Nat) : Int)) (e-k))
      (Q.dyadic (-(m:Int)) e) := by
    by_cases hte : t ≤ e
    · have hlow := dyadic_at_lower (-(m:Int)) e (e-(k:Int)) (by
        dsimp [k]
        rw [Int.toNat_of_nonneg (by omega)]
        omega)
      rw [show e - (e-(k:Int)) = (k:Int) by omega] at hlow
      exact Qeq_symm (by simpa [hmul, Int.neg_mul] using hlow)
    · have hk0 : k = 0 := by
        dsimp [k]
        rw [Int.toNat_of_nonpos (by omega)]
      rw [hk0]
      simp [Nat.shiftLeft_eq, Q.Eq]
  have hactual : Q.Eq (-qp) q := Qeq_symm hqneg
  have heqneg : Q.Eq (-Q.dyadic ((m <<< k : Nat) : Int) (e-k))
      (Q.dyadic (-(m:Int)) e) :=
    Qeq_trans (qeq_dyadic_neg ((m <<< k : Nat) : Int) (e-k)) heq
  exact isNearest_congr fmt heqneg hactual hn

theorem finite_add_isNearest (fmt : Format) (s₁ s₂ : Sign)
    (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (q : Q)
    (hq : valQ (UnpackedFloat.add fmt (.finite s₁ m₁ e₁ h₁)
      (.finite s₂ m₂ e₂ h₂)) = some q) :
    IsNearest fmt (Q.dyadic (s₁.apply (m₁ : Int)) e₁ +
      Q.dyadic (s₂.apply (m₂ : Int)) e₂) q (TieEven fmt) := by
  let g := min e₁ e₂
  let a := s₁.apply (m₁ <<< (e₁-g).toNat)
  let b := s₂.apply (m₂ <<< (e₂-g).toNat)
  let z := a + b
  have hqN : valQ (UnpackedFloat.normalize fmt z g .positive) = some q := by
    simpa [UnpackedFloat.add, UnpackedFloat.decreaseExponent, g, a, b, z] using hq
  have hbase : Q.Eq (Q.dyadic (s₁.apply (m₁ : Int)) e₁ +
      Q.dyadic (s₂.apply (m₂ : Int)) e₂) (Q.dyadic z g) := by
    have hadd : Q.Eq
        (Q.dyadic (s₁.apply (m₁ : Int)) e₁ + Q.dyadic (s₂.apply (m₂ : Int)) e₂)
        (Q.dyadic (s₁.apply (m₁ <<< (e₁-g).toNat) : Int) g +
         Q.dyadic (s₂.apply (m₂ <<< (e₂-g).toNat) : Int) g) := by
      refine Qeq_add (a := Q.dyadic (s₁.apply (m₁ : Int)) e₁)
        (a' := Q.dyadic (s₁.apply (m₁ <<< (e₁-g).toNat) : Int) g)
        (b := Q.dyadic (s₂.apply (m₂ : Int)) e₂)
        (b' := Q.dyadic (s₂.apply (m₂ <<< (e₂-g).toNat) : Int) g) ?_ ?_
      · exact dyadic_align s₁ m₁ e₁ g (by dsimp [g]; omega)
      · exact dyadic_align s₂ m₂ e₂ g (by dsimp [g]; omega)
    exact Qeq_trans hadd (by simpa [a, b, z] using dyadic_add_same a b g)
  rcases Int.lt_trichotomy z 0 with hz | hz | hz
  · have hmz : 0 < (-z).toNat := by
      omega
    have hqn : valQ (UnpackedFloat.round fmt .negative (-z).toNat g) = some q := by
      unfold UnpackedFloat.normalize at hqN
      rw [Int.compare_eq_lt.mpr hz] at hqN
      exact hqN
    have hn := negative_round_full fmt (-z).toNat g q hmz hqn
    have hzq : Q.Eq (Q.dyadic (-( (-z).toNat : Int)) g) (Q.dyadic z g) := by
      have hzn : -(((-z).toNat : Int)) = z := by omega
      rw [hzn]
      unfold Q.Eq
      rfl
    exact isNearest_congr fmt (Qeq_trans hzq (Qeq_symm hbase)) (by rfl) hn
  · have hq0 : q = (0 : Q) := by
      unfold UnpackedFloat.normalize at hqN
      rw [Int.compare_eq_eq.mpr hz] at hqN
      simpa [valQ] using hqN.symm
    have hz0 : Q.Eq (0 : Q) (Q.dyadic z g) := by
      rw [hz]
      unfold Q.Eq Q.dyadic
      have hznum : Q.num (0 : Q) = 0 := rfl
      have hzden : Q.den (0 : Q) = 1 := rfl
      split <;> simp [hznum, hzden]
    subst q
    exact isNearest_congr fmt (Qeq_trans hz0 (Qeq_symm hbase)) (by rfl)
      (exact_isNearest fmt 0 (zero_repr_local fmt))
  · have hmz : 0 < z.toNat := by
      omega
    have hqp : valQ (UnpackedFloat.round fmt .positive z.toNat g) = some q := by
      unfold UnpackedFloat.normalize at hqN
      rw [Int.compare_eq_gt.mpr hz] at hqN
      exact hqN
    have hp := positive_round_full fmt z.toNat g q hmz hqp
    have hzq : Q.Eq (Q.dyadic (z.toNat : Int) g) (Q.dyadic z g) := by
      have hzn : (z.toNat : Int) = z := by omega
      rw [hzn]
      unfold Q.Eq
      rfl
    exact isNearest_congr fmt (Qeq_trans hzq (Qeq_symm hbase)) (by rfl) hp


abbrev exactAdd (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) : Q :=
  Q.dyadic (s₁.apply (m₁ : Int)) e₁ + Q.dyadic (s₂.apply (m₂ : Int)) e₂

/-- Finite addition is nearest-even on its exact dyadic sum. -/
theorem add_correct (fmt : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat)
    (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (qr : Q)
    (hr : valQ (UnpackedFloat.add fmt (.finite s₁ m₁ e₁ h₁)
      (.finite s₂ m₂ e₂ h₂)) = some qr) :
    IsNearest fmt (exactAdd s₁ s₂ m₁ m₂ e₁ e₂) qr (TieEven fmt) := by
  exact finite_add_isNearest fmt s₁ s₂ m₁ m₂ e₁ e₂ h₁ h₂ qr hr

#print axioms add_correct

end LeanModels.SoftFloat

namespace LeanModels.SoftFloat
open Float.Model
open Float.Model.UnpackedFloat (Sign)

abbrev exactSub (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) : Q :=
  Q.dyadic (s₁.apply (m₁ : Int)) e₁ - Q.dyadic (s₂.apply (m₂ : Int)) e₂

/-- Finite subtraction is nearest-even on its exact dyadic difference. -/
theorem finite_sub_isNearest (fmt : Format) (s₁ s₂ : Sign)
    (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (q : Q)
    (hq : valQ (UnpackedFloat.sub fmt (.finite s₁ m₁ e₁ h₁)
      (.finite s₂ m₂ e₂ h₂)) = some q) :
    IsNearest fmt (Q.dyadic (s₁.apply (m₁ : Int)) e₁ -
      Q.dyadic (s₂.apply (m₂ : Int)) e₂) q (TieEven fmt) := by
  let g := min e₁ e₂
  let a := s₁.apply (m₁ <<< (e₁-g).toNat)
  let b := s₂.apply (m₂ <<< (e₂-g).toNat)
  let z := a - b
  have hqN : valQ (UnpackedFloat.normalize fmt z g .positive) = some q := by
    simpa [UnpackedFloat.sub, UnpackedFloat.decreaseExponent, g, a, b, z] using hq
  have hbase : Q.Eq (Q.dyadic (s₁.apply (m₁ : Int)) e₁ -
      Q.dyadic (s₂.apply (m₂ : Int)) e₂) (Q.dyadic z g) := by
    have hsub : Q.Eq
        (Q.dyadic (s₁.apply (m₁ : Int)) e₁ - Q.dyadic (s₂.apply (m₂ : Int)) e₂)
        (Q.dyadic (s₁.apply (m₁ <<< (e₁-g).toNat) : Int) g -
         Q.dyadic (s₂.apply (m₂ <<< (e₂-g).toNat) : Int) g) := by
      refine Qeq_sub (a := Q.dyadic (s₁.apply (m₁ : Int)) e₁)
        (a' := Q.dyadic (s₁.apply (m₁ <<< (e₁-g).toNat) : Int) g)
        (b := Q.dyadic (s₂.apply (m₂ : Int)) e₂)
        (b' := Q.dyadic (s₂.apply (m₂ <<< (e₂-g).toNat) : Int) g) ?_ ?_
      · exact dyadic_align s₁ m₁ e₁ g (by dsimp [g]; omega)
      · exact dyadic_align s₂ m₂ e₂ g (by dsimp [g]; omega)
    exact Qeq_trans hsub (by simpa [a, b, z] using dyadic_sub a b g)
  rcases Int.lt_trichotomy z 0 with hz | hz | hz
  · have hmz : 0 < (-z).toNat := by
      omega
    have hqn : valQ (UnpackedFloat.round fmt .negative (-z).toNat g) = some q := by
      unfold UnpackedFloat.normalize at hqN
      rw [Int.compare_eq_lt.mpr hz] at hqN
      exact hqN
    have hn := negative_round_full fmt (-z).toNat g q hmz hqn
    have hzq : Q.Eq (Q.dyadic (-( (-z).toNat : Int)) g) (Q.dyadic z g) := by
      have hzn : -(((-z).toNat : Int)) = z := by omega
      rw [hzn]
      unfold Q.Eq
      rfl
    exact isNearest_congr fmt (Qeq_trans hzq (Qeq_symm hbase)) (by rfl) hn
  · have hq0 : q = (0 : Q) := by
      unfold UnpackedFloat.normalize at hqN
      rw [Int.compare_eq_eq.mpr hz] at hqN
      simpa [valQ] using hqN.symm
    have hz0 : Q.Eq (0 : Q) (Q.dyadic z g) := by
      rw [hz]
      unfold Q.Eq Q.dyadic
      have hznum : Q.num (0 : Q) = 0 := rfl
      have hzden : Q.den (0 : Q) = 1 := rfl
      split <;> simp [hznum, hzden]
    subst q
    exact isNearest_congr fmt (Qeq_trans hz0 (Qeq_symm hbase)) (by rfl)
      (exact_isNearest fmt 0 (zero_repr_local fmt))
  · have hmz : 0 < z.toNat := by
      omega
    have hqp : valQ (UnpackedFloat.round fmt .positive z.toNat g) = some q := by
      unfold UnpackedFloat.normalize at hqN
      rw [Int.compare_eq_gt.mpr hz] at hqN
      exact hqN
    have hp := positive_round_full fmt z.toNat g q hmz hqp
    have hzq : Q.Eq (Q.dyadic (z.toNat : Int) g) (Q.dyadic z g) := by
      have hzn : (z.toNat : Int) = z := by omega
      rw [hzn]
      unfold Q.Eq
      rfl
    exact isNearest_congr fmt (Qeq_trans hzq (Qeq_symm hbase)) (by rfl) hp

theorem sub_correct (fmt : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat)
    (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (qr : Q)
    (hr : valQ (UnpackedFloat.sub fmt (.finite s₁ m₁ e₁ h₁)
      (.finite s₂ m₂ e₂ h₂)) = some qr) :
    IsNearest fmt (exactSub s₁ s₂ m₁ m₂ e₁ e₂) qr (TieEven fmt) := by
  exact finite_sub_isNearest fmt s₁ s₂ m₁ m₂ e₁ e₂ h₁ h₂ qr hr

#print axioms sub_correct

end LeanModels.SoftFloat
