/-
# SoftFloat, layer 2 — exact-input round-to-nearest-even correctness

This module packages the checked bridge from core's `roundWithAccuracy` to the
`IsNearest` specification. It imports the declarative rounding algebra and the
core-operation lemmas, while keeping the theorem independent of any fixed
binary format.
-/
import LeanModels.SoftFloat.Mul
import LeanModels.SoftFloat.Theorems

namespace LeanModels.SoftFloat

open Float.Model

 theorem Qeq_neg {a b : Q} (h : Q.Eq a b) : Q.Eq (-a) (-b) := by
  change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  simpa [Int.neg_mul] using congrArg Neg.neg h

 theorem Qeq_add {a a' b b' : Q} (ha : Q.Eq a a') (hb : Q.Eq b b') : Q.Eq (a+b) (a'+b') := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * b'.den) =
    (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * b.den)
  change a.num * (a'.den : Int) = a'.num * (a.den : Int) at ha
  change b.num * (b'.den : Int) = b'.num * (b.den : Int) at hb
  simp only [Int.add_mul, Int.mul_add]
  calc
   a.num * ↑b.den * (↑a'.den * ↑b'.den) + b.num * ↑a.den * (↑a'.den * ↑b'.den)
      = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) +
        (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by ac_rfl
   _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) +
        (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by rw [ha, hb]
   _ = a'.num * ↑b'.den * (↑a.den * ↑b.den) +
        b'.num * ↑a'.den * (↑a.den * ↑b.den) := by ac_rfl

 theorem Qeq_sub {a a' b b' : Q} (ha : Q.Eq a a') (hb : Q.Eq b b') : Q.Eq (a-b) (a'-b') := by
   exact Qeq_add ha (Qeq_neg hb)

 theorem Qeq_abs {a b : Q} (h : Q.Eq a b) : Q.Eq (Q.abs a) (Q.abs b) := by
   change (a.num.natAbs : Int) * (b.den : Int) = (b.num.natAbs : Int) * (a.den : Int)
   change a.num * (b.den : Int) = b.num * (a.den : Int) at h
   by_cases ha : 0 ≤ a.num
   · have hb : 0 ≤ b.num := by
       by_cases hb : 0 ≤ b.num
       · exact hb
       · have hp : 0 < (a.den : Int) := by have hx := a.den_pos; omega
         have hq : 0 < (b.den : Int) := by have hx := b.den_pos; omega
         have hleft : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (by omega)
         have hright : b.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hp
         exfalso; omega
     rw [Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hb]
     exact h
   · have ha' : a.num < 0 := by omega
     have hb' : b.num < 0 := by
       by_cases hb : 0 ≤ b.num
       · have hp : 0 < (a.den : Int) := by have hx := a.den_pos; omega
         have hq : 0 < (b.den : Int) := by have hx := b.den_pos; omega
         have hleft : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha' (by omega)
         have hright : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (by omega)
         exfalso; omega
       · exact by omega
     have hna : (a.num.natAbs : Int) = -a.num := by
       rw [← Int.natAbs_neg]
       exact Int.natAbs_of_nonneg (by omega)
     have hnb : (b.num.natAbs : Int) = -b.num := by
       rw [← Int.natAbs_neg]
       exact Int.natAbs_of_nonneg (by omega)
     rw [hna, hnb]
     simpa [Int.neg_mul] using h

 theorem Qeq_dist {a a' b b' : Q} (ha : Q.Eq a a') (hb : Q.Eq b b') : Q.Eq (Q.dist a b) (Q.dist a' b') := by
   exact Qeq_abs (Qeq_sub ha hb)

open Float.Model
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)



 theorem Qle_congr {a a' b b' : Q} (ha : Q.Eq a a') (hb : Q.Eq b b') : Q.Le a b ↔ Q.Le a' b' := by
   change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ↔
      a'.num * (b'.den : Int) ≤ b'.num * (a'.den : Int)
   change a.num * (a'.den : Int) = a'.num * (a.den : Int) at ha
   change b.num * (b'.den : Int) = b'.num * (b.den : Int) at hb
   have hk0 : 0 < (a.den : Int) * (b.den : Int) := by
      apply Int.mul_pos
      · exact_mod_cast (show 0 < a.den from a.den_pos)
      · exact_mod_cast (show 0 < b.den from b.den_pos)
   have hk1 : 0 < (a'.den : Int) * (b'.den : Int) := by
      apply Int.mul_pos
      · exact_mod_cast (show 0 < a'.den from a'.den_pos)
      · exact_mod_cast (show 0 < b'.den from b'.den_pos)
   have hL : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
       (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
      calc
       _ = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
       _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
       _ = _ := by ac_rfl
   have hR : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
       (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
      calc
       _ = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
       _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
       _ = _ := by ac_rfl
   constructor
   · intro h
     have hs := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk1)
     rw [hL, hR] at hs
     exact Int.le_of_mul_le_mul_right hs hk0
   · intro h
     have hs := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk0)
     rw [← hL, ← hR] at hs
     exact Int.le_of_mul_le_mul_right hs hk1

 theorem dist_eq_common (a b : Int) (e g h : Int) (he : h ≤ e) (hg : h ≤ g) :
   Q.Eq (Q.dist (Q.dyadic a e) (Q.dyadic b g))
      (Q.dyadic ((a * 2 ^ (e-h).toNat - b * 2 ^ (g-h).toNat).natAbs) h) := by
   have ha := dyadic_at_lower a e h he
   have hb := dyadic_at_lower b g h hg
   exact Qeq_trans (Qeq_dist ha hb)
      (dist_dyadic (a * 2 ^ (e-h).toNat) (b * 2 ^ (g-h).toNat) h)

 theorem dist_le_common_iff (a b c : Int) (e g k h : Int)
    (he : h ≤ e) (hg : h ≤ g) (hk : h ≤ k) :
    Q.Le (Q.dist (Q.dyadic a e) (Q.dyadic b g))
         (Q.dist (Q.dyadic a e) (Q.dyadic c k)) ↔
    (a * 2 ^ (e-h).toNat - b * 2 ^ (g-h).toNat).natAbs ≤
      (a * 2 ^ (e-h).toNat - c * 2 ^ (k-h).toNat).natAbs := by
   apply (Qle_congr (dist_eq_common a b e g h he hg)
      (dist_eq_common a c e k h he hk)).trans
   simpa using (dyadic_le_iff
      (↑(a * 2 ^ (e-h).toNat - b * 2 ^ (g-h).toNat).natAbs)
      (↑(a * 2 ^ (e-h).toNat - c * 2 ^ (k-h).toNat).natAbs) h)

def nearestMultipleEven (v s : Int) : Int :=
  let c := v / s
  let r := v % s
  if 2 * r < s then c
  else if s < 2 * r then c + 1
  else c + c % 2

theorem nearestMultipleEven_bound (v s j : Int) (hs : 0 < s) :
    (v - nearestMultipleEven v s * s).natAbs ≤ (v - j * s).natAbs := by
  have hr0 : 0 <= v % s := Int.emod_nonneg v (by omega)
  have hrs : v % s < s := Int.emod_lt_of_pos v hs
  have hdiv : v / s * s + v % s = v := Int.ediv_mul_add_emod v s
  have hmul : v - j * s = (v / s - j) * s + v % s := by rw [Int.sub_mul]; omega
  have hmin := multiple_dist_ge v s j hs
  unfold nearestMultipleEven; dsimp
  by_cases hlo : 2 * (v % s) < s
  · rw [if_pos hlo]
    have hc : (v - (v / s) * s).natAbs = (v % s).toNat := by
      have hcast : ((v - (v / s) * s).natAbs : Int) = ((v % s).toNat : Int) := by
        rw [show v - v / s * s = v % s by omega, Int.natAbs_of_nonneg hr0, Int.toNat_of_nonneg hr0]
      exact_mod_cast hcast
    rw [hc]; have hminNat : (min (v % s) (s - v % s)).toNat <= (v-j*s).natAbs := Int.toNat_le.mpr hmin
    exact Nat.le_trans (by omega) hminNat
  · rw [if_neg hlo]; by_cases hhi : s < 2 * (v % s)
    · rw [if_pos hhi]
      have hc : (v - (v / s + 1) * s).natAbs = (s - v % s).toNat := by
        have hid : v - (v / s + 1) * s = -(s - v % s) := by rw [Int.add_mul]; omega
        have hcast : ((v - (v / s + 1) * s).natAbs : Int) = ((s - v % s).toNat : Int) := by
          rw [hid, Int.natAbs_neg, Int.natAbs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        exact_mod_cast hcast
      rw [hc]; have hminNat : (min (v % s) (s - v % s)).toNat <= (v-j*s).natAbs := Int.toNat_le.mpr hmin
      exact Nat.le_trans (by omega) hminNat
    · rw [if_neg hhi]; have htie : 2*(v%s)=s := by omega
      rcases Int.emod_two_eq (v/s) with hpar | hpar
      · rw [show (v/s)%2=0 from hpar, Int.add_zero]
        have hc : (v - (v / s) * s).natAbs = (v % s).toNat := by
          have hcast : ((v - (v / s) * s).natAbs : Int) = ((v % s).toNat : Int) := by rw [show v-v/s*s=v%s by omega, Int.natAbs_of_nonneg hr0, Int.toNat_of_nonneg hr0]
          exact_mod_cast hcast
        rw [hc]; apply Int.toNat_le.mpr; exact Int.le_trans (by omega) hmin
      · rw [show (v/s)%2=1 from hpar]; have hc : (v - (v / s + 1) * s).natAbs = (s - v % s).toNat := by
          have hid : v - (v / s + 1) * s = -(s - v % s) := by rw [Int.add_mul]; omega
          have hcast : ((v - (v / s + 1) * s).natAbs : Int) = ((s - v % s).toNat : Int) := by rw [hid, Int.natAbs_neg, Int.natAbs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          exact_mod_cast hcast
        rw [hc]; apply Int.toNat_le.mpr; exact Int.le_trans (by omega) hmin


theorem positive_selector_nearest_common
    (fmt : Float.Model.Format) (q y : Q) (g : Int) (A B S : Int)
    (hm : 0 ≤ A) (hs : 0 < S) (hgmin : g ≤ fmt.minExponent) (hge : g ≤ e) (hgt : g ≤ t)
    (hq : Q.Eq q (Q.dyadic A g)) (hy : Q.Eq y (Q.dyadic B g))
    (hsel : B = nearestMultipleEven A S * S)
    (hrepr : ReprQ fmt y)
    (hcand_gap : ∀ (c d : Int), c.natAbs < 2 ^ fmt.mantissaBits →
      fmt.minExponent ≤ d → d < t →
      c * 2 ^ (d-g).toNat < (2 ^ (fmt.mantissaBits - 1) : Int) * S ∧
      (2 ^ (fmt.mantissaBits - 1) : Int) * S ≤ A)
    (hgrid : ∀ (c d : Int), t ≤ d →
      ∃ j : Int, c * 2 ^ (d-g).toNat = j * S)
    (htie : TieEven fmt y) :
    IsNearest fmt q y (TieEven fmt) := by
  refine ⟨hrepr, ?_, fun _ => htie⟩
  intro z hz
  obtain ⟨c, d, hc, hd, hcz⟩ := hz
  have hgd : g ≤ d := by omega
  have hzd : Q.Eq z (Q.dyadic (c * 2 ^ (d-g).toNat) g) :=
    Qeq_trans hcz (dyadic_at_lower c d g hgd)
  apply (Qle_congr (Qeq_dist hq hy) (Qeq_dist hq hzd)).mpr
  apply (Qle_congr (dist_dyadic A B g)
    (dist_dyadic A (c * 2 ^ (d-g).toNat) g)).mpr
  apply (dyadic_le_iff ((A-B).natAbs)
    ((A-c * 2 ^ (d-g).toNat).natAbs) g).mpr
  by_cases htd : t ≤ d
  · obtain ⟨j, hj⟩ := hgrid c d htd
    rw [hj, hsel]
    exact_mod_cast nearestMultipleEven_bound A S j hs
  · have hgap := hcand_gap c d hc hd (by omega)
    have hL : (A-B).natAbs ≤
        (A - (2 ^ (fmt.mantissaBits - 1) : Int) * S).natAbs := by
      rw [hsel]
      exact_mod_cast nearestMultipleEven_bound A S
        (2 ^ (fmt.mantissaBits - 1) : Int) hs
    have hnonneg1 : 0 ≤ A - (2 ^ (fmt.mantissaBits - 1) : Int) * S := by omega
    have hnonneg2 : 0 ≤ A - c * 2 ^ (d-g).toNat := by omega
    have hL' : (A-B).natAbs ≤ (A - (2 ^ (fmt.mantissaBits - 1) : Int) * S).natAbs := hL
    have hL'' : ((A-B).natAbs : Int) ≤ ((A - (2 ^ (fmt.mantissaBits - 1) : Int) * S).natAbs : Int) := by exact_mod_cast hL'
    have hC : ((A - (2 ^ (fmt.mantissaBits - 1) : Int) * S).natAbs : Int) ≤ ((A-c * 2 ^ (d-g).toNat).natAbs : Int) := by
      rw [Int.natAbs_of_nonneg hnonneg1, Int.natAbs_of_nonneg hnonneg2]
      omega
    exact Int.le_trans hL'' hC

open Float.Model
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)

def nearestMultipleEvenNat (v s : Nat) : Nat :=
  let c := v / s
  let r := v % s
  if 2 * r < s then c
  else if s < 2 * r then c + 1
  else c + c % 2

theorem selector_cast (m k : Nat) :
    (nearestMultipleEvenNat m (2^k) : Int) =
      nearestMultipleEven (m : Int) (2^k : Int) := by
  unfold nearestMultipleEvenNat nearestMultipleEven
  have hdiv : ((m / 2^k : Nat) : Int) = (m:Int) / (2^k:Int) := Int.natCast_ediv _ _
  have hmod : ((m % 2^k : Nat) : Int) = (m:Int) % (2^k:Int) := Int.natCast_emod _ _
  by_cases h1 : 2 * (m % 2^k) < 2^k
  · have h1' : (2:Int) * (m % 2^k) < (2^k:Int) := by exact_mod_cast h1
    simp [h1, h1', hdiv, hmod]
  · by_cases h2 : 2^k < 2 * (m % 2^k)
    · have h1' : ¬ (2:Int) * (m % 2^k) < (2^k:Int) := by exact_mod_cast h1
      have h2' : (2^k:Int) < 2 * (m % 2^k) := by exact_mod_cast h2
      simp [h1, h1', h2, h2', hdiv, hmod]
    · have h1' : ¬ (2:Int) * (m % 2^k) < (2^k:Int) := by exact_mod_cast h1
      have h2' : ¬ (2^k:Int) < 2 * (m % 2^k) := by exact_mod_cast h2
      simp [h1, h1', h2, h2', hdiv, hmod]

theorem log_bounds (m : Nat) (hm : 0 < m) :
   2 ^ m.log2 ≤ m ∧ m < 2 ^ (m.log2 + 1) := by
  exact (Nat.log2_eq_iff (by omega)).mp rfl
 theorem log_bounds_cast (m : Nat) (hm : 0 < m) :
   (2 : Int) ^ m.log2 ≤ m ∧ (m:Int) < (2:Int) ^ (m.log2 + 1) := by
   have h := log_bounds m hm
   constructor
   · exact_mod_cast h.1
   · exact_mod_cast h.2

theorem roundedMantissa_eq_nearestMultipleEvenNat (m k : Nat) :
    ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> k).roundedMantissa =
      nearestMultipleEvenNat m (2 ^ k) := by
  unfold nearestMultipleEvenNat
  cases k with
  | zero =>
      simp [HShiftRight.hShiftRight, Nat.repeat, ExtendedMantissa.ofMantissaAndAccuracy,
        ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven, Nat.mod_one]
  | succ n =>
      rw [roundedMantissa_eq_roundHalfEven m n]

theorem first_shift_selector (fmt : Format) (m : Nat) (e : Int) :
   let t := fmt.targetExponent (totalExponent m e)
   let k := (t-e).toNat
   (UnpackedFloat.shiftToTargetExponent fmt m e .exact).2 = e + k ∧
   (UnpackedFloat.shiftToTargetExponent fmt m e .exact).1.mantissa = m / 2^k ∧
   (UnpackedFloat.shiftToTargetExponent fmt m e .exact).1.roundedMantissa =
      nearestMultipleEvenNat m (2^k) := by
  dsimp
  unfold UnpackedFloat.shiftToTargetExponent UnpackedFloat.shiftToExponent
  constructor
  · simp
  constructor
  · exact em_shift_mantissa _ _
  · exact roundedMantissa_eq_nearestMultipleEvenNat m _


 theorem selector_upper_nat (m S P : Nat) (hS : 0 < S) (hm : m < P*S) :
    nearestMultipleEvenNat m S ≤ P := by
  unfold nearestMultipleEvenNat
  have hdiv : S * (m / S) + m % S = m := Nat.div_add_mod m S
  have hr0 : m % S < S := Nat.mod_lt _ hS
  have hq : m / S < P := by
    apply (Nat.mul_lt_mul_left hS).mp
    have hh : S * (m / S) < P * S := by omega
    simpa [Nat.mul_comm P S] using hh
  by_cases h1 : 2 * (m % S) < S
  · simp [h1]; omega
  · by_cases h2 : S < 2 * (m % S)
    · simp [h1, h2]
      have hq' : m / S + 1 ≤ P := by omega
      simp [h1, h2]
      omega
    · have ht : 2 * (m % S) = S := by omega
      simp [h1, h2]
      rcases Nat.mod_two_eq_zero_or_one (m / S) with hp | hp <;> simp [hp] <;> omega

 theorem selector_lower_nat (m S P : Nat) (hS : 0 < S) (hm : P*S ≤ m) :
    P ≤ nearestMultipleEvenNat m S := by
  unfold nearestMultipleEvenNat
  have hdiv : S * (m / S) + m % S = m := Nat.div_add_mod m S
  have hr0 : m % S < S := Nat.mod_lt _ hS
  have hq : P ≤ m / S := by
    apply Nat.le_of_not_gt
    intro hlt
    have hqle : m / S + 1 ≤ P := by omega
    have hmul : S * (m / S + 1) ≤ P * S := by
      have hh := Nat.mul_le_mul_right S hqle
      simpa [Nat.mul_add, Nat.add_mul, Nat.mul_comm] using hh
    have hltm : m < S * (m / S + 1) := by rw [Nat.mul_add]; omega
    omega
  by_cases h1 : 2 * (m % S) < S
  · simp [h1]; omega
  · by_cases h2 : S < 2 * (m % S)
    · simp [h1, h2]; omega
    · have ht : 2 * (m % S) = S := by omega
      simp [h1, h2]
      rcases Nat.mod_two_eq_zero_or_one (m / S) with hp | hp <;> simp [hp] <;> omega

open Float.Model

 theorem input_lt_precision_grid (fmt : Format) (m : Nat) (e : Int) (hm : 0 < m) :
    let t := fmt.targetExponent (totalExponent m e)
    let k := (t-e).toNat
    m < 2 ^ fmt.mantissaBits * 2 ^ k := by
  dsimp
  have hlog := log_bounds m hm
  let p := fmt.mantissaBits
  let l := m.log2
  let total := (l : Int) + 1 + e
  let t := max (total - (p:Int)) fmt.minExponent
  let k := (t-e).toNat
  have ht : total - (p:Int) ≤ t := Int.le_max_left _ _
  have hke : (total - (p:Int) - e) ≤ (k:Int) := by
    dsimp [k]
    by_cases h : 0 ≤ t-e
    · rw [Int.toNat_of_nonneg h]
      omega
    · have hneg : t-e ≤ 0 := by
        have hh : t-e < 0 := Int.lt_of_not_ge h
        omega
      have hk0 : (t-e).toNat = 0 := Int.toNat_of_nonpos hneg
      rw [hk0]
      omega
  have hpl : (l+1:Nat) ≤ p + k := by
    have hi : (l:Int) + 1 ≤ (p:Int) + (k:Int) := by
      dsimp [total] at hke
      omega
    omega
  have hpow : 2 ^ (l+1) ≤ 2 ^ (p+k) := Nat.pow_le_pow_right (by omega) hpl
  have hmk : 2 ^ (p+k) = 2 ^ p * 2 ^ k := by rw [Nat.pow_add]
  change m < 2 ^ p * 2 ^ k
  rw [← hmk]
  exact Nat.lt_of_lt_of_le hlog.2 hpow


open Float.Model
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)


open Float.Model
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)
theorem second_shift_cases (fmt : Format) (r : Nat) (e1 : Int)
    (hr : r ≤ 2 ^ fmt.mantissaBits) (he1 : fmt.minExponent ≤ e1) :
    let k2 := (fmt.targetExponent (totalExponent r e1) - e1).toNat
    (r < 2 ^ fmt.mantissaBits ∧ k2 = 0) ∨
      (r = 2 ^ fmt.mantissaBits ∧ k2 = 1) := by
  dsimp
  have hp : 1 ≤ fmt.mantissaBits := by
    simp only [Float.Model.Format.mantissaBits]
    omega
  by_cases hrp : r = 2 ^ fmt.mantissaBits
  · right
    refine ⟨hrp, ?_⟩
    have hlogpow : (2 ^ fmt.mantissaBits).log2 = fmt.mantissaBits := by
      have hn : 2 ^ fmt.mantissaBits ≠ 0 :=
        Nat.ne_of_gt (Nat.pow_pos (by omega))
      apply (Nat.log2_eq_iff hn).2
      constructor
      · exact Nat.le_refl _
      · rw [Nat.pow_succ]
        have hp2 : 0 < 2 ^ fmt.mantissaBits := Nat.pow_pos (by omega)
        omega
    subst r
    simp only [totalExponent, Format.targetExponent, hlogpow]
    have hmin : fmt.minExponent ≤ e1 + 1 := by omega
    have hcollapse : (↑fmt.mantissaBits + 1 + e1 - (fmt.mantissaBits : Int)) = e1 + 1 := by omega
    rw [hcollapse, Int.max_eq_left hmin]
    have hone : e1 + 1 - e1 = (1 : Int) := by omega
    rw [hone]
    decide
  · left
    have hle : r < 2 ^ fmt.mantissaBits := by omega
    refine ⟨hle, ?_⟩
    by_cases hr0 : r = 0
    · subst r
      simp only [totalExponent, Float.Model.Format.targetExponent, Nat.log2_zero, Int.ofNat_zero]
      have hmax : max (e1 + 1 - (fmt.mantissaBits : Int)) fmt.minExponent ≤ e1 :=
        (Int.max_le).2 ⟨by omega, he1⟩
      change (max (0 + 1 + e1 - (fmt.mantissaBits : Int)) fmt.minExponent - e1).toNat = 0
      exact Int.toNat_of_nonpos (by omega)

    · have hlog := log_bounds r (Nat.pos_of_ne_zero hr0)
      have hlogp : r.log2 + 1 ≤ fmt.mantissaBits := by
        apply Nat.le_of_not_gt
        intro hbad
        have hpowl : 2 ^ fmt.mantissaBits ≤ 2 ^ r.log2 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp only [totalExponent, Float.Model.Format.targetExponent]
      have hbase : (r.log2 : Int) + 1 + e1 - (fmt.mantissaBits : Int) ≤ e1 := by omega
      have hmax : max ((r.log2 : Int) + 1 + e1 - (fmt.mantissaBits : Int)) fmt.minExponent ≤ e1 :=
        (Int.max_le).2 ⟨hbase, he1⟩
      exact Int.toNat_of_nonpos (by omega)



open Float.Model
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)

theorem output_shape_signed (fmt : Format) (s : Sign) (m : Nat) (e : Int) (q : Q)
    (hm : 0 < m)
    (hq : valQ (UnpackedFloat.roundWithAccuracy fmt s m e .exact) = some q) :
    let t := fmt.targetExponent (totalExponent m e)
    let k := (t-e).toNat
    let r := nearestMultipleEvenNat m (2^k)
    let e1 := e + k
    (r = 0 ∧ Q.Eq q 0) ∨
      (0 < r ∧ r < 2 ^ fmt.mantissaBits ∧ Q.Eq q (Q.dyadic (s.apply (r:Int)) e1)) ∨
      (r = 2 ^ fmt.mantissaBits ∧ Q.Eq q (Q.dyadic (s.apply ((2 ^ (fmt.mantissaBits-1) : Nat):Int)) (e1+1))) := by
  dsimp
  let t := fmt.targetExponent (totalExponent m e)
  let k := (t-e).toNat
  let r := nearestMultipleEvenNat m (2^k)
  let e1 := e + k
  change (r = 0 ∧ Q.Eq q 0) ∨
      (0 < r ∧ r < 2 ^ fmt.mantissaBits ∧ Q.Eq q (Q.dyadic (s.apply (r:Int)) e1)) ∨
      (r = 2 ^ fmt.mantissaBits ∧ Q.Eq q (Q.dyadic (s.apply ((2 ^ (fmt.mantissaBits-1) : Nat):Int)) (e1+1)))
  have hfirst : UnpackedFloat.shiftToTargetExponent fmt m e .exact =
      ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> k, e1) := by
    simp [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent, t, k, e1]
  simp only [UnpackedFloat.roundWithAccuracy] at hq
  rw [hfirst] at hq
  simp only [Prod.fst, Prod.snd] at hq
  have hm1 : ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> k).roundedMantissa = r :=
    roundedMantissa_eq_nearestMultipleEvenNat m k
  rw [hm1] at hq
  let k2 := (fmt.targetExponent (totalExponent r e1) - e1).toNat
  have hmin : fmt.minExponent ≤ e1 := by
    dsimp [e1, k, t]
    have ht : fmt.minExponent ≤ fmt.targetExponent (totalExponent m e) := by
      exact Int.le_max_right _ _
    omega
  have hrle : r ≤ 2 ^ fmt.mantissaBits := by
    apply selector_upper_nat m (2^k) (2^fmt.mantissaBits) (Nat.two_pow_pos k)
    simpa [t, k] using input_lt_precision_grid fmt m e hm
  have hcases := second_shift_cases fmt r e1 hrle hmin
  have hm2 : (UnpackedFloat.shiftToTargetExponent fmt r e1 .exact).1.mantissa = r / 2 ^ k2 := by
    unfold UnpackedFloat.shiftToTargetExponent
    exact shiftToExponent_mantissa r e1 (fmt.targetExponent (totalExponent r e1)) .exact
  have he2 : (UnpackedFloat.shiftToTargetExponent fmt r e1 .exact).2 = e1 + k2 := by
    unfold UnpackedFloat.shiftToTargetExponent
    exact shiftToExponent_exp r e1 (fmt.targetExponent (totalExponent r e1)) .exact
  rw [hm2, he2] at hq
  by_cases hz : r = 0
  · left
    refine ⟨hz, ?_⟩
    have hquot : r / 2 ^ k2 = 0 := by simp [hz]
    simp [valQ, hquot] at hq
    have hval : (0 : Q) = q := by simpa using hq
    subst q
    simp [Q.Eq]
  · rcases hcases with hsmall | hcarry
    · right; left
      have hk20 : k2 = 0 := hsmall.2
      have hrpos : 0 < r := Nat.pos_of_ne_zero hz
      have hrlt := hsmall.1
      refine ⟨hrpos, hrlt, ?_⟩
      have hrzero : r / 2 ^ k2 ≠ 0 := by simp [hk20, hz]
      simp [valQ, hrzero, hk20, hz] at hq
      have hval : Q.dyadic (s.apply (r:Int)) e1 = q := by simpa [Sign.apply] using hq
      subst q
      simp [Q.Eq]
    · right; right
      have hrc : r = 2 ^ fmt.mantissaBits := hcarry.1
      have hk21 : k2 = 1 := hcarry.2
      refine ⟨hrc, ?_⟩
      rw [hrc] at hq
      have hp : 1 ≤ fmt.mantissaBits := by
        simp only [Float.Model.Format.mantissaBits]
        omega
      have hdiv : 2 ^ fmt.mantissaBits / 2 = 2 ^ (fmt.mantissaBits - 1) := by
        rw [show fmt.mantissaBits = (fmt.mantissaBits - 1) + 1 by omega,
          Nat.pow_succ]
        simp
      have hnot : ¬ (2 ^ fmt.mantissaBits < 2) := by
        have hpw : 2 ≤ 2 ^ fmt.mantissaBits := by
          rw [show 2 = 2 ^ 1 by decide]
          exact Nat.pow_le_pow_right (by omega) hp
        omega
      simp [hk21, hdiv, valQ, Sign.apply, hnot] at hq
      have hval : Q.dyadic (s.apply ((2 ^ (fmt.mantissaBits - 1) : Nat) : Int)) (e1 + 1) = q := by
        simpa [Sign.apply] using hq
      cases s <;> subst q <;> simp [Q.Eq, Sign.apply]

 theorem nearestMultipleEvenNat_scale (m S C : Nat) (hS : 0 < S) (hC : 0 < C) :
    nearestMultipleEvenNat (m*C) (S*C) = nearestMultipleEvenNat m S := by
  unfold nearestMultipleEvenNat
  have hdiv : (m*C) / (S*C) = m/S := Nat.mul_div_mul_right m S hC
  have hmod : (m*C) % (S*C) = (m%S)*C := Nat.mul_mod_mul_right C m S
  rw [hdiv, hmod]
  have h1c : 2 * (m % S * C) < S * C ↔ 2 * (m % S) < S := by
    rw [show 2 * (m % S * C) = (2 * (m % S)) * C by simp [Nat.mul_assoc]]
    exact Nat.mul_lt_mul_right hC
  have h2c : S * C < 2 * (m % S * C) ↔ S < 2 * (m % S) := by
    rw [show 2 * (m % S * C) = (2 * (m % S)) * C by simp [Nat.mul_assoc]]
    exact Nat.mul_lt_mul_right hC
  by_cases h1 : 2 * (m % S) < S
  · simp [h1c, h2c, h1]
  · by_cases h2 : S < 2 * (m % S)
    · simp [h1c, h2c, h1, h2]
    · have ht : 2 * (m % S) = S := by omega
      simp only [h1c, h2c, h1, h2]
 theorem scaled_selector_int (m k j : Nat) :
    nearestMultipleEven ((m * 2^j : Nat) : Int) ((2^(k+j) : Nat) : Int) =
      nearestMultipleEven (m : Int) ((2^k : Nat) : Int) := by
  have hc1 := selector_cast (m * 2^j) (k+j)
  have hc2 := selector_cast m k
  have hs := nearestMultipleEvenNat_scale m (2^k) (2^j) (Nat.two_pow_pos k) (Nat.two_pow_pos j)
  have htarget : nearestMultipleEven ((m * 2^j : Nat) : Int) ((2 : Int)^(k+j)) =
      nearestMultipleEven (m : Int) ((2 : Int)^k) := by
    rw [← hc1, ← hc2]
    rw [Nat.pow_add]
    exact_mod_cast hs
  change nearestMultipleEven ((m * 2^j : Nat) : Int) ((2 : Int)^(k+j)) =
      nearestMultipleEven (m : Int) ((2 : Int)^k)
  exact htarget
open Float.Model

theorem lower_exp_gap_nat2 (M D T : Nat) (c : Int)
    (hM : 1 ≤ M) (hDT : D < T) (hc : c.natAbs < 2 ^ M) :
    c * (2 ^ D : Nat) < (2 ^ (M - 1) : Nat) * 2 ^ T := by
  have hT : 1 ≤ T := by omega
  have hpowD : 2 ^ D ≤ 2 ^ (T - 1) := by
    apply Nat.pow_le_pow_right (by omega)
    omega
  have hpowPos : 0 < 2 ^ D := Nat.two_pow_pos D
  by_cases hcn : 0 ≤ c
  · have hcprod : c.natAbs * 2 ^ D < (2 ^ M) * 2 ^ D := by
      exact Nat.mul_lt_mul_of_pos_right hc hpowPos
    have hpowProd : (2 ^ M : Nat) * 2 ^ D ≤ 2 ^ M * 2 ^ (T - 1) := by
      exact Nat.mul_le_mul_left _ hpowD
    have hsplitM : M = (M - 1) + 1 := by omega
    have hsplitT : T = (T - 1) + 1 := by omega
    have hswap : 2 ^ M * 2 ^ (T - 1) = 2 ^ (M - 1) * 2 ^ T := by
      rw [hsplitM, hsplitT, Nat.pow_succ, Nat.pow_succ]
      have hA : T - 1 + 1 - 1 = T - 1 := by omega
      have hB : M - 1 + 1 - 1 = M - 1 := by omega
      rw [hA, hB]
      ac_rfl
    have hnat : c.natAbs * 2 ^ D < (2 ^ (M - 1) : Nat) * 2 ^ T := by
      rw [← hswap]
      exact Nat.lt_of_lt_of_le hcprod hpowProd
    have hi : (c.natAbs : Int) * ((2 ^ D : Nat) : Int) <
        ((2 ^ (M - 1) : Nat) : Int) * ((2 ^ T : Nat) : Int) := by
      exact_mod_cast hnat
    simpa [Int.natAbs_of_nonneg hcn] using hi
  · have hcp : c < 0 := by omega
    have hright : 0 ≤ ((2 ^ (M - 1) : Nat) : Int) * ((2 ^ T : Nat) : Int) := by
      apply Int.mul_nonneg
      · exact_mod_cast Nat.zero_le _
      · exact_mod_cast Nat.zero_le _
    have hleft : c * (2 ^ D : Nat) < 0 := by
      have hpowI : 0 < (2 ^ D : Int) := by exact_mod_cast hpowPos
      exact Int.mul_neg_of_neg_of_pos hcp hpowI
    exact Int.lt_of_lt_of_le hleft hright

theorem dyadic_grid_factor2 (c : Int) (g t d : Int)
    (hgt : g ≤ t) (htd : t ≤ d) :
    ∃ j : Int, c * (2 : Int) ^ (d-g).toNat =
      j * (2 : Int) ^ (t-g).toNat := by
  refine ⟨c * (2 : Int) ^ (d-t).toNat, ?_⟩
  have htg : 0 ≤ t-g := by omega
  have hdg : 0 ≤ d-g := by omega
  have hdt : 0 ≤ d-t := by omega
  have hsum : (d-g).toNat = (t-g).toNat + (d-t).toNat := by
    have hsumI : ((d-g).toNat : Int) = ((t-g).toNat : Int) + ((d-t).toNat : Int) := by
      rw [Int.toNat_of_nonneg hdg, Int.toNat_of_nonneg htg,
        Int.toNat_of_nonneg hdt]
      omega
    exact_mod_cast hsumI
  rw [hsum, Int.pow_add]
  ac_rfl

theorem lower_grid_gap2 (p : Nat) (c : Int) (g t d : Int)
    (hp : 1 ≤ p) (hgt : g ≤ t) (hgd : g ≤ d) (hdlt : d < t)
    (hc : c.natAbs < 2 ^ p) :
    c * (2 : Int) ^ (d-g).toNat <
      (2 : Int) ^ (p-1) * (2 : Int) ^ (t-g).toNat := by
  have hD : (d-g).toNat < (t-g).toNat := by
    have hdg' : 0 ≤ d-g := by omega
    have htg' : 0 ≤ t-g := by omega
    have hD' : ((d-g).toNat : Int) < ((t-g).toNat : Int) := by
      rw [Int.toNat_of_nonneg hdg', Int.toNat_of_nonneg htg']
      omega
    exact_mod_cast hD'
  have hnat := lower_exp_gap_nat2 p (d-g).toNat (t-g).toNat c
    (by omega) hD hc
  exact_mod_cast hnat

theorem selector_interleaving_nearest2
    (fmt : Float.Model.Format) (q y : Q) (g t : Int) (A B S : Int)
    (hq : Q.Eq q (Q.dyadic A g))
    (hy : Q.Eq y (Q.dyadic B g))
    (hgt : g ≤ t)
    (hs : 0 < S)
    (hS : S = (2 : Int) ^ (t-g).toNat)
    (hsel : B = nearestMultipleEven A S * S)
    (hrepr : ReprQ fmt y)
    (hcand : ∀ z, ReprQ fmt z →
      ∃ c d : Int, c.natAbs < 2 ^ fmt.mantissaBits ∧ fmt.minExponent ≤ d ∧ g ≤ d ∧
        Q.Eq z (Q.dyadic (c * (2 : Int) ^ (d-g).toNat) g))
    (hmid : g = t ∨ fmt.minExponent = t ∨
      (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤ A)
    (htie : TieEven fmt y) :
    IsNearest fmt q y (TieEven fmt) := by
  refine ⟨hrepr, ?_, fun _ => htie⟩
  intro z hz
  obtain ⟨c, d, hc, hmd, hgd, hcz⟩ := hcand z hz
  apply (Qle_congr (Qeq_dist hq hy) (Qeq_dist hq hcz)).mpr
  apply (Qle_congr (dist_dyadic A B g)
    (dist_dyadic A (c * (2 : Int) ^ (d-g).toNat) g)).mpr
  apply (dyadic_le_iff ((A-B).natAbs : Int)
    ((A-c * (2 : Int) ^ (d-g).toNat).natAbs : Int) g).mpr
  by_cases htd : t ≤ d
  · obtain ⟨j, hj⟩ := dyadic_grid_factor2 c g t d (by omega) htd
    rw [hj, hsel, ← hS]
    exact_mod_cast nearestMultipleEven_bound A S j hs
  · have hdlt : d < t := by omega
    rcases hmid with hgt' | hmin' | hmid'
    · omega
    · omega
    · have hgap := lower_grid_gap2 fmt.mantissaBits c g t d
        (by simp only [Float.Model.Format.mantissaBits]; omega) (by omega) hgd hdlt hc
      have hmidA : (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤ A := hmid'
      have hmid' : (2 : Int) ^ (fmt.mantissaBits - 1) *
          (2 : Int) ^ (t-g).toNat ≤ A := by simpa [hS] using hmidA
      have hL : (A-B).natAbs ≤
          (A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs := by
        rw [hsel]
        exact_mod_cast nearestMultipleEven_bound A S
          ((2 : Int) ^ (fmt.mantissaBits - 1)) hs
      have hnonneg1 : 0 ≤ A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := by omega
      have hgapS : c * (2 : Int) ^ (d-g).toNat <
          (2 : Int) ^ (fmt.mantissaBits - 1) * S := by simpa [hS] using hgap
      have hnonneg2 : 0 ≤ A - c * (2 : Int) ^ (d-g).toNat := by
        omega
      have hL' : ((A-B).natAbs : Int) ≤
          ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) := by
        exact_mod_cast hL
      have habs1 : ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) =
          A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := by
        exact_mod_cast Int.natAbs_of_nonneg hnonneg1
      have habs2 : ((A - c * (2 : Int) ^ (d-g).toNat).natAbs : Int) =
          A - c * (2 : Int) ^ (d-g).toNat := by
        exact_mod_cast Int.natAbs_of_nonneg hnonneg2
      have hbound : A - (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤
          A - c * (2 : Int) ^ (d-g).toNat := by
        rw [hS]
        omega
      calc
        ((A-B).natAbs : Int) ≤ ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) := hL'
        _ = A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := habs1
        _ ≤ A - c * (2 : Int) ^ (d-g).toNat := hbound
        _ = ((A - c * (2 : Int) ^ (d-g).toNat).natAbs : Int) := habs2.symm

open Float.Model
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)

theorem repr_candidate_at_grid2
    (fmt : Format) (z : Q) (g : Int) (hgmin : g ≤ fmt.minExponent) (hz : ReprQ fmt z) :
    ∃ c d : Int, c.natAbs < 2 ^ fmt.mantissaBits ∧ fmt.minExponent ≤ d ∧ g ≤ d ∧
      Q.Eq z (Q.dyadic (c * (2 : Int) ^ (d-g).toNat) g) := by
  obtain ⟨c, d, hc, hd, hcz⟩ := hz
  have hgd : g ≤ d := by omega
  exact ⟨c, d, hc, hd, hgd, Qeq_trans hcz (dyadic_at_lower c d g hgd)⟩

open Float.Model

 theorem mul_eq_zero_of_nonneg_lt {S k r : Int} (hs : 0 < S) (hr : 0 ≤ r)
    (hlt : 2*r < S) (heq : 2*r = k*S) : k = 0 := by
  by_cases hk : k ≤ 0
  · by_cases hk0 : k = 0
    · exact hk0
    · have hkn : k < 0 := by omega
      have hm : k*S < 0 := Int.mul_neg_of_neg_of_pos hkn hs
      omega
  · have hk1 : 1 ≤ k := by omega
    have hm : S ≤ k*S := step_le_mul k S hs hk1
    omega
 theorem mul_eq_zero_of_nonneg_lt2 {S k x : Int} (hs : 0 < S) (hx : 0 ≤ x)
    (hlt : x < S) (heq : x = k*S) : k = 0 := by
  by_cases hk : k ≤ 0
  · by_cases hk0 : k = 0
    · exact hk0
    · have hkn : k < 0 := by omega
      have hm : k*S < 0 := Int.mul_neg_of_neg_of_pos hkn hs
      omega
  · have hk1 : 1 ≤ k := by omega
    have hm : S ≤ k*S := step_le_mul k S hs hk1
    omega
 theorem selector_tie_even (A S B C : Int) (hs : 0 < S)
    (hsel : B = nearestMultipleEven A S * S)
    (hgrid : ∃ j : Int, C = j * S)
    (hneq : B ≠ C)
    (heq : (A - B).natAbs = (A - C).natAbs) : B % 2 = 0 := by
  have hr0 : 0 ≤ A % S := Int.emod_nonneg A (by omega)
  have hrs : A % S < S := Int.emod_lt_of_pos A hs
  have hdiv : A / S * S + A % S = A := Int.ediv_mul_add_emod A S
  rcases hgrid with ⟨j, rfl⟩
  have habs := (Int.natAbs_eq_natAbs_iff.mp heq)
  clear heq
  unfold nearestMultipleEven at hsel
  dsimp at hsel
  by_cases hlo : 2 * (A % S) < S
  · rw [if_pos hlo] at hsel
    rcases habs with hsame | hopp
    · apply False.elim; apply hneq
      have hj : j = A / S := by omega
      calc B = A / S * S := hsel
           _ = j * S := by rw [hj]
    · have hk : j - A / S = 0 := by
        apply mul_eq_zero_of_nonneg_lt hs hr0 hlo
        rw [← hdiv] at hopp
        rw [hsel] at hopp
        simp only [Int.sub_mul, Int.add_mul, Int.neg_sub] at hopp ⊢
        omega
      apply False.elim; apply hneq
      have hj : j = A / S := by omega
      calc B = A / S * S := hsel
           _ = j * S := by rw [hj]
  · by_cases hhi : S < 2 * (A % S)
    · rw [if_neg hlo, if_pos hhi] at hsel
      rcases habs with hsame | hopp
      · apply False.elim; apply hneq
        have hj : j = A / S + 2 := by omega
        calc B = (A / S + 1) * S := hsel
             _ = j * S := by rw [hj]; simp only [Int.add_mul]; omega
      · have hcoef : j - A / S = 0 := by
          apply mul_eq_zero_of_nonneg_lt2 hs
            (by omega : 0 ≤ 2 * (A % S) - S)
            (by omega : 2 * (A % S) - S < S)
          rw [hsel] at hopp
          simp only [Int.add_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg] at hopp
          rw [Int.sub_mul]
          have hrem : A % S = A - A / S * S := by omega
          rw [hrem]
          have hsum := congrArg (fun x : Int => x + A) hopp
          simp only [Int.one_mul, Int.mul_sub, Int.add_assoc, Int.add_left_comm, Int.add_comm] at hsum
          have hsimp : 2 * A - S - A / S * S = j * S := by omega
          calc 2 * (A - A / S * S) - S = (2 * A - S - A / S * S) - A / S * S := by omega
               _ = j * S - A / S * S := by rw [hsimp]
        exfalso
        have hrem2 : A % S = A - A / S * S := by omega
        have hopp2 := hopp
        rw [hsel] at hopp2
        simp only [Int.add_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg] at hopp2
        have hsum2 := congrArg (fun x : Int => x + A) hopp2
        simp only [Int.one_mul, Int.mul_sub, Int.add_assoc, Int.add_left_comm, Int.add_comm] at hsum2
        have hsimp2 : 2 * A - S - A / S * S = j * S := by omega
        have hj : j = A / S := by omega
        have hzero : (2 * (A % S) - S) = 0 := by
          rw [hrem2]
          calc 2 * (A - A / S * S) - S = (2 * A - S - A / S * S) - A / S * S := by omega
               _ = j * S - A / S * S := by rw [hsimp2]
               _ = 0 := by rw [hj]; simp
        omega
    · have htie : 2 * (A % S) = S := by omega
      rw [if_neg hlo, if_neg hhi] at hsel
      have hS : S = 2 * (A % S) := by omega
      have hs2 : S % 2 = 0 := by rw [hS, Int.mul_emod]; omega
      simp [hsel, Int.mul_emod, hs2]

 theorem tieEven_of_even_canonical_grid (fmt : Format) (y : Q) (B g : Int)
    (hcan : IsCanonical fmt B g) (hy : Q.Eq y (Q.dyadic B g))
    (heven : B % 2 = 0) : TieEven fmt y := ⟨B, g, hcan, hy, heven⟩

theorem selector_tie_even_quotient (A S B C : Int) (hs : 0 < S)
    (hsel : B = nearestMultipleEven A S * S)
    (hgrid : ∃ j : Int, C = j * S)
    (hneq : B ≠ C)
    (heq : (A - B).natAbs = (A - C).natAbs) :
    nearestMultipleEven A S % 2 = 0 := by
  have hr0 : 0 ≤ A % S := Int.emod_nonneg A (by omega)
  have hrs : A % S < S := Int.emod_lt_of_pos A hs
  have hdiv : A / S * S + A % S = A := Int.ediv_mul_add_emod A S
  rcases hgrid with ⟨j, rfl⟩
  have habs := (Int.natAbs_eq_natAbs_iff.mp heq)
  clear heq
  unfold nearestMultipleEven at hsel ⊢
  dsimp at hsel ⊢
  by_cases hlo : 2 * (A % S) < S
  · rw [if_pos hlo] at hsel ⊢
    rcases habs with hsame | hopp
    · exfalso; apply hneq
      have hj : j = A / S := by omega
      calc B = A / S * S := hsel
           _ = j * S := by rw [hj]
    · have hk : j - A / S = 0 := by
        apply mul_eq_zero_of_nonneg_lt hs hr0 hlo
        rw [← hdiv] at hopp
        rw [hsel] at hopp
        simp only [Int.sub_mul, Int.add_mul, Int.neg_sub] at hopp ⊢
        omega
      exfalso; apply hneq
      have hj : j = A / S := by omega
      calc B = A / S * S := hsel
           _ = j * S := by rw [hj]
  · by_cases hhi : S < 2 * (A % S)
    · rw [if_neg hlo, if_pos hhi] at hsel ⊢
      rcases habs with hsame | hopp
      · exfalso; apply hneq
        have hj : j = A / S + 2 := by omega
        calc B = (A / S + 1) * S := hsel
             _ = j * S := by rw [hj]; simp only [Int.add_mul]; omega
      · have hcoef : j - A / S = 0 := by
          apply mul_eq_zero_of_nonneg_lt2 hs
            (by omega : 0 ≤ 2 * (A % S) - S)
            (by omega : 2 * (A % S) - S < S)
          rw [hsel] at hopp
          simp only [Int.add_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg] at hopp
          rw [Int.sub_mul]
          have hrem : A % S = A - A / S * S := by omega
          rw [hrem]
          have hsum := congrArg (fun x : Int => x + A) hopp
          simp only [Int.one_mul, Int.mul_sub, Int.add_assoc, Int.add_left_comm, Int.add_comm] at hsum
          have hsimp : 2 * A - S - A / S * S = j * S := by omega
          calc 2 * (A - A / S * S) - S = (2 * A - S - A / S * S) - A / S * S := by omega
               _ = j * S - A / S * S := by rw [hsimp]
        exfalso
        have hrem2 : A % S = A - A / S * S := by omega
        have hopp2 := hopp
        rw [hsel] at hopp2
        simp only [Int.add_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg] at hopp2
        have hsum2 := congrArg (fun x : Int => x + A) hopp2
        simp only [Int.one_mul, Int.mul_sub, Int.add_assoc, Int.add_left_comm, Int.add_comm] at hsum2
        have hsimp2 : 2 * A - S - A / S * S = j * S := by omega
        have hj : j = A / S := by omega
        have hzero : (2 * (A % S) - S) = 0 := by
          rw [hrem2]
          calc 2 * (A - A / S * S) - S = (2 * A - S - A / S * S) - A / S * S := by omega
               _ = j * S - A / S * S := by rw [hsimp2]
               _ = 0 := by rw [hj]; simp
        omega
    · have htie : 2 * (A % S) = S := by omega
      rw [if_neg hlo, if_neg hhi] at hsel ⊢
      have hparity := Int.emod_two_eq (A / S)
      rcases hparity with hpar | hpar
      · rw [hpar]
        simpa using hpar
      · rw [hpar]
        omega

open Float.Model

theorem Qeq_symm {a b : Q} (h : Q.Eq a b) : Q.Eq b a := by
  unfold Q.Eq at h ⊢
  omega

theorem dyadic_eq_iff (a b g : Int) : Q.Eq (Q.dyadic a g) (Q.dyadic b g) ↔ a = b := by
  unfold Q.Eq Q.dyadic
  by_cases hg : 0 ≤ g
  · simp only [if_pos hg]
    have hp : (0 : Int) < 2 ^ g.toNat := Int.pow_pos (by decide)
    constructor
    · intro h
      have hpne : (2 : Int) ^ g.toNat ≠ 0 := by
        intro hz; omega
      have h' : a * (2 : Int)^g.toNat = b * (2 : Int)^g.toNat := by simpa using h
      exact Int.eq_of_mul_eq_mul_right hpne h'
    · intro h; rw [h]
  · simp only [if_neg hg]
    have hp : (0 : Int) < (2 : Int) ^ (-g).toNat := Int.pow_pos (by decide)
    constructor
    · intro h
      have hpne : ((2 : Int) ^ (-g).toNat) ≠ 0 := by
        intro hz; omega
      have h' : a * ((2 : Int)^(-g).toNat) = b * ((2 : Int)^(-g).toNat) := by simpa using h
      exact Int.eq_of_mul_eq_mul_right hpne h'
    · intro h; rw [h]

 theorem selector_interleaving_nearest_cond
    (fmt : Float.Model.Format) (q y : Q) (g t : Int) (A B S : Int)
    (hq : Q.Eq q (Q.dyadic A g))
    (hy : Q.Eq y (Q.dyadic B g))
    (hgt : g ≤ t)
    (hs : 0 < S)
    (hS : S = (2 : Int) ^ (t-g).toNat)
    (hsel : B = nearestMultipleEven A S * S)
    (hrepr : ReprQ fmt y)
    (hcand : ∀ z, ReprQ fmt z →
      ∃ c d : Int, c.natAbs < 2 ^ fmt.mantissaBits ∧ fmt.minExponent ≤ d ∧ g ≤ d ∧
        Q.Eq z (Q.dyadic (c * (2 : Int) ^ (d-g).toNat) g))
    (hmid : g = t ∨ fmt.minExponent = t ∨
      (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤ A)
    (htie : (∃ z, ReprQ fmt z ∧ ¬ Q.Eq z y ∧
      Q.Eq (Q.dist q z) (Q.dist q y)) → TieEven fmt y) :
    IsNearest fmt q y (TieEven fmt) := by
  refine ⟨hrepr, ?_, htie⟩
  · intro z hz
    obtain ⟨c, d, hc, hmd, hgd, hcz⟩ := hcand z hz
    apply (Qle_congr (Qeq_dist hq hy) (Qeq_dist hq hcz)).mpr
    apply (Qle_congr (dist_dyadic A B g)
      (dist_dyadic A (c * (2 : Int) ^ (d-g).toNat) g)).mpr
    apply (dyadic_le_iff ((A-B).natAbs : Int)
      ((A-c * (2 : Int) ^ (d-g).toNat).natAbs : Int) g).mpr
    by_cases htd : t ≤ d
    · obtain ⟨j, hj⟩ := dyadic_grid_factor2 c g t d (by omega) htd
      rw [hj, hsel, ← hS]
      exact_mod_cast nearestMultipleEven_bound A S j hs
    · have hdlt : d < t := by omega
      rcases hmid with hgt' | hmin' | hmid'
      · omega
      · omega
      · have hgap := lower_grid_gap2 fmt.mantissaBits c g t d
          (by simp only [Float.Model.Format.mantissaBits]; omega) (by omega) hgd hdlt hc
        have hmidA : (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤ A := hmid'
        have hmid' : (2 : Int) ^ (fmt.mantissaBits - 1) *
            (2 : Int) ^ (t-g).toNat ≤ A := by simpa [hS] using hmidA
        have hL : (A-B).natAbs ≤
            (A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs := by
          rw [hsel]
          exact_mod_cast nearestMultipleEven_bound A S
            ((2 : Int) ^ (fmt.mantissaBits - 1)) hs
        have hnonneg1 : 0 ≤ A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := by omega
        have hnonneg2 : 0 ≤ A - c * (2 : Int) ^ (d-g).toNat := by omega
        have hL' : ((A-B).natAbs : Int) ≤
            ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) := by exact_mod_cast hL
        have habs1 : ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) =
            A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := by exact_mod_cast Int.natAbs_of_nonneg hnonneg1
        have habs2 : ((A - c * (2 : Int) ^ (d-g).toNat).natAbs : Int) =
            A - c * (2 : Int) ^ (d-g).toNat := by exact_mod_cast Int.natAbs_of_nonneg hnonneg2
        have hbound : A - (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤
            A - c * (2 : Int) ^ (d-g).toNat := by rw [hS]; omega
        calc
          ((A-B).natAbs : Int) ≤ ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) := hL'
          _ = A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := habs1
          _ ≤ A - c * (2 : Int) ^ (d-g).toNat := hbound
          _ = ((A - c * (2 : Int) ^ (d-g).toNat).natAbs : Int) := habs2.symm



open Float.Model

theorem canonical_of_target_positive (fmt : Format) (r : Nat) (e : Int)
    (hr : 0 < r) (he : fmt.minExponent ≤ e)
    (ht : fmt.targetExponent (totalExponent r e) = e) :
    IsCanonical fmt (r : Int) e := by
  have hp : 1 ≤ fmt.mantissaBits := by simp only [Float.Model.Format.mantissaBits]; omega
  have hlog := log_bounds r hr
  unfold Float.Model.Format.targetExponent totalExponent at ht
  have hleft : (r.log2:Int) + 1 + e - fmt.mantissaBits ≤ e := by
    have := Int.le_max_left ((r.log2:Int) + 1 + e - fmt.mantissaBits) fmt.minExponent
    omega
  have hlogp : r.log2 + 1 ≤ fmt.mantissaBits := by omega
  have hlt : r < 2 ^ fmt.mantissaBits := by
    have hpow : 2 ^ (r.log2 + 1) ≤ 2 ^ fmt.mantissaBits :=
      Nat.pow_le_pow_right (by omega) hlogp
    exact Nat.lt_of_lt_of_le hlog.2 hpow
  by_cases hmin : e = fmt.minExponent
  · exact ⟨by simpa using hlt, Or.inr hmin⟩
  · have hminlt : fmt.minExponent < e := by omega
    have hleft_ge : fmt.minExponent ≤ (r.log2:Int) + 1 + e - fmt.mantissaBits := by
      by_cases hge : fmt.minExponent ≤ (r.log2:Int) + 1 + e - fmt.mantissaBits
      · exact hge
      · have hlt' : (r.log2:Int) + 1 + e - fmt.mantissaBits < fmt.minExponent := by omega
        have hmax : max ((r.log2:Int) + 1 + e - fmt.mantissaBits) fmt.minExponent =
            fmt.minExponent := Int.max_eq_right (by omega)
        omega
    have heq : (r.log2:Int) + 1 + e - fmt.mantissaBits = e := by
      have hmax : max ((r.log2:Int) + 1 + e - fmt.mantissaBits) fmt.minExponent = e := ht
      rw [Int.max_eq_left hleft_ge] at hmax
      exact hmax
    have hlogp' : (fmt.mantissaBits - 1 : Int) ≤ r.log2 := by omega
    have hlow : (2 : Nat) ^ (fmt.mantissaBits - 1) ≤ r := by
      have hpw : 2 ^ (fmt.mantissaBits - 1) ≤ 2 ^ r.log2 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans hpw hlog.1
    exact ⟨by simpa using hlt, Or.inl (by simpa using hlow)⟩


open Float.Model

theorem qeq_of_dist_eq_zero {q z : Q} (h : Q.Eq (Q.dist q z) 0) : Q.Eq z q := by
  change (Q.dist q z).num * ((0 : Q).den : Int) = (0 : Q).num * (Q.dist q z).den at h
  simp [Q.dist, Q.abs, Q.sub] at h
  have hden : (0 : Q).den = 1 := rfl
  have hnum : (0 : Q).num = 0 := rfl
  have hz : (q - z).num.natAbs = 0 := by
    rw [hden, hnum] at h
    simpa using h
  have hz' : (q - z).num = 0 := Int.natAbs_eq_zero.mp hz
  change z.num * (q.den : Int) = q.num * (z.den : Int)
  change q.num * (z.den : Int) + (-z.num) * (q.den : Int) = 0 at hz'
  let X : Int := q.num * (z.den : Int)
  let Y : Int := z.num * (q.den : Int)
  have hXY : X + -Y = 0 := by
    simpa only [X, Y, Int.neg_mul] using hz'
  have hYX : Y = X := by omega
  simpa [X, Y] using hYX



theorem selector_cast_general (m s : Nat) (hs : 0 < s) :
    (nearestMultipleEvenNat m s : Int) = nearestMultipleEven (m : Int) (s : Int) := by
  unfold nearestMultipleEvenNat nearestMultipleEven
  have hdiv : ((m / s : Nat) : Int) = (m:Int) / (s:Int) := Int.natCast_ediv _ _
  have hmod : ((m % s : Nat) : Int) = (m:Int) % (s:Int) := Int.natCast_emod _ _
  by_cases h1 : 2 * (m % s) < s
  · have h1' : (2:Int) * (m % s) < (s:Int) := by exact_mod_cast h1
    simp [h1, h1', hdiv, hmod]
  · by_cases h2 : s < 2 * (m % s)
    · have h1' : ¬ (2:Int) * (m % s) < (s:Int) := by exact_mod_cast h1
      have h2' : (s:Int) < 2 * (m % s) := by exact_mod_cast h2
      simp [h1, h1', h2, h2', hdiv, hmod]
    · have h1' : ¬ (2:Int) * (m % s) < (s:Int) := by exact_mod_cast h1
      have h2' : ¬ (s:Int) < 2 * (m % s) := by exact_mod_cast h2
      simp [h1, h1', h2, h2', hdiv, hmod]


theorem nearestMultipleEven_exact (v s j : Int) (hs : 0 < s)
    (hv : v = j * s) : nearestMultipleEven v s = j := by
  unfold nearestMultipleEven
  have hdiv : v / s = j := by
    rw [hv]
    exact Int.mul_ediv_cancel j (by omega)
  have hmod : v % s = 0 := by
    rw [hv]
    simpa [Int.mul_comm] using Int.mul_emod_left j s
  rw [hdiv, hmod]
  simp [hs]


open Float.Model
open Float.Model.UnpackedFloat (Sign ExtendedMantissa Accuracy)

theorem positive_output_bridge_basic (fmt : Format) (m : Nat) (e : Int) (q : Q)
    (hm : 0 < m)
    (hq : valQ (UnpackedFloat.roundWithAccuracy fmt .positive m e .exact) = some q) :
    ∃ (g t A B S : Int),
      g ≤ fmt.minExponent ∧ g = min fmt.minExponent e ∧
      t = fmt.targetExponent (totalExponent m e) ∧ g ≤ t ∧
      Q.Eq (Q.dyadic (m : Int) e) (Q.dyadic A g) ∧
      Q.Eq q (Q.dyadic B g) ∧
      B = nearestMultipleEven A S * S ∧
      0 < S ∧ S = (2 : Int) ^ (t-g).toNat := by
  let t := fmt.targetExponent (totalExponent m e)
  let k := (t-e).toNat
  let r := nearestMultipleEvenNat m (2^k)
  let e1 := e + k
  let g := min fmt.minExponent e
  let A : Int := (m : Int) * (2 : Int) ^ (e-g).toNat
  let S : Int := (2 : Int) ^ (t-g).toNat
  have hgmin : g ≤ fmt.minExponent := by dsimp [g]; omega
  have hge : g ≤ e := by dsimp [g]; omega
  have hgt : g ≤ t := by dsimp [g, t, Format.targetExponent]; omega
  have hA : Q.Eq (Q.dyadic (m : Int) e) (Q.dyadic A g) := by
    dsimp [A]
    exact dyadic_at_lower (m : Int) e g hge
  have hshape := output_shape_signed fmt .positive m e q hm hq
  dsimp [t, k, r, e1] at hshape
  by_cases hte : t ≤ e
  · have hk0 : (t-e).toNat = 0 := Int.toNat_of_nonpos (by omega)
    have hr : nearestMultipleEvenNat m 1 = m := by
      unfold nearestMultipleEvenNat
      simp [Nat.mod_eq_zero_of_dvd]
    rw [hk0, hr] at hshape
    have hmlt : m < 2 ^ fmt.mantissaBits := by
      rcases hshape with hz | hn | hc
      · omega
      · exact hn.2.1
      · have : m = 2 ^ fmt.mantissaBits := hc.1
        subst m
        have hp : 1 ≤ fmt.mantissaBits := by simp only [Float.Model.Format.mantissaBits]; omega
        have hpowpos : 0 < 2 ^ fmt.mantissaBits := Nat.two_pow_pos _
        have hlog : (2 ^ fmt.mantissaBits).log2 = fmt.mantissaBits := by
          rw [Nat.log2_eq_iff (Nat.ne_of_gt hpowpos), Nat.pow_succ]
          omega
        dsimp [t, totalExponent, Format.targetExponent] at hte
        omega
    have hqout : Q.Eq q (Q.dyadic (m : Int) e) := by
      rcases hshape with hz | hn | hc
      · omega
      · simpa [Sign.apply] using hn.2.2
      · omega
    let j : Int := (m : Int) * (2 : Int) ^ (e-t).toNat
    have hAS : A = j * S := by
      dsimp [A, S, j]
      have hsum : (e-t).toNat + (t-g).toNat = (e-g).toNat := by
        have hi : ((e-t).toNat : Int) + ((t-g).toNat : Int) = (e-g).toNat := by
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega)]
          omega
        exact_mod_cast hi
      rw [← hsum, Int.pow_add]
      ac_rfl
    have hsel : nearestMultipleEven A S = j := by
      exact nearestMultipleEven_exact A S j (by dsimp [S]; exact Int.pow_pos (by decide)) hAS
    refine ⟨g, t, A, A, S, hgmin, rfl, rfl, hgt, hA, ?_, ?_, ?_, ?_⟩
    · exact Qeq_trans hqout (dyadic_at_lower (m : Int) e g hge)
    · rw [hsel, hAS]
    · dsimp [S]; exact Int.pow_pos (by decide)
    · rfl
  · have hte' : e < t := by omega
    rcases hshape with hz | hn | hc
    · have hsc := scaled_selector_int m (t-e).toNat (e-g).toNat
      have hsel0 : nearestMultipleEven A S = nearestMultipleEven (m : Int) ((2 ^ (t-e).toNat : Nat) : Int) := by
        dsimp [A, S]
        have hsum : (e-g).toNat + (t-e).toNat = (t-g).toNat := by
          have hi : ((e-g).toNat : Int) + ((t-e).toNat : Int) = (t-g).toNat := by
            rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
            omega
          exact_mod_cast hi
        have hsum' : (t-e).toNat + (e-g).toNat = (t-g).toNat := by
          calc
            (t-e).toNat + (e-g).toNat = (e-g).toNat + (t-e).toNat := Nat.add_comm _ _
            _ = (t-g).toNat := hsum
        have hpow : (2 : Int) ^ (t-g).toNat =
            (2 : Int) ^ (t-e).toNat * (2 : Int) ^ (e-g).toNat := by
          rw [← hsum', Int.pow_add]
        rw [hsum'] at hsc
        exact hsc
      have hcastR : (r : Int) = nearestMultipleEven (m : Int) ((2 ^ (t-e).toNat : Nat) : Int) := by
        dsimp [r]
        exact selector_cast_general m (2 ^ (t-e).toNat) (Nat.two_pow_pos _)
      have hsel : nearestMultipleEven A S = 0 := by
        rw [hsel0, ← hcastR]
        exact_mod_cast hz.1
      refine ⟨g, t, A, 0, S, hgmin, rfl, rfl, hgt, hA, ?_, ?_, ?_, ?_⟩
      · have hzero : Q.Eq (0 : Q) (Q.dyadic 0 g) := by
          have hz : Q.num (0 : Q) = 0 := rfl
          have hd : Q.den (0 : Q) = 1 := rfl
          unfold Q.Eq Q.dyadic
          split <;> simp [hz, hd]
        exact Qeq_trans hz.2 hzero
      · simp [hsel]
      · exact Int.pow_pos (by decide)
      · rfl
    · let B : Int := (r : Int) * (2 : Int) ^ ((e + (t-e).toNat)-g).toNat
      have hqout : Q.Eq q (Q.dyadic (r : Int) (e + (t-e).toNat)) := by
        simpa [Sign.apply] using hn.2.2
      have hsum : (e-g).toNat + (t-e).toNat = (t-g).toNat := by
        have hi : ((e-g).toNat : Int) + ((t-e).toNat : Int) = (t-g).toNat := by
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega)]
          omega
        exact_mod_cast hi
      have hsc := scaled_selector_int m (t-e).toNat (e-g).toNat
      have hsel0 : nearestMultipleEven A S = nearestMultipleEven (m : Int) ((2 ^ (t-e).toNat : Nat) : Int) := by
        dsimp [A, S]
        have hsum' : (t-e).toNat + (e-g).toNat = (t-g).toNat := by
          calc
            (t-e).toNat + (e-g).toNat = (e-g).toNat + (t-e).toNat := Nat.add_comm _ _
            _ = (t-g).toNat := hsum
        have hpow : (2 : Int) ^ (t-g).toNat =
            (2 : Int) ^ (t-e).toNat * (2 : Int) ^ (e-g).toNat := by
          rw [← hsum', Int.pow_add]
        rw [hsum'] at hsc
        exact hsc
      have hcastR : (r : Int) = nearestMultipleEven (m : Int) ((2 ^ (t-e).toNat : Nat) : Int) := by
        dsimp [r]
        exact selector_cast_general m (2 ^ (t-e).toNat) (Nat.two_pow_pos _)
      have hsel : nearestMultipleEven A S = (r : Int) := by
        rw [hsel0, ← hcastR]
      refine ⟨g, t, A, B, S, hgmin, rfl, rfl, hgt, hA, ?_, ?_, ?_, ?_⟩
      · exact Qeq_trans hqout (by dsimp [B]; exact dyadic_at_lower _ _ _ (by omega))
      · dsimp [B, S]; rw [hsel]
        congr 1
        have hi : ((e + (t-e).toNat)-g).toNat = (t-g).toNat := by
          rw [Int.toNat_of_nonneg (by omega)]
          have hk : ((t-e).toNat : Int) = t-e := by rw [Int.toNat_of_nonneg (by omega)]
          omega
        rw [hi]
      · dsimp [S]; exact Int.pow_pos (by decide)
      · rfl
    · let B : Int := (2 : Int) ^ (fmt.mantissaBits - 1) *
        (2 : Int) ^ ((e + (t-e).toNat + 1)-g).toNat
      have hqout : Q.Eq q (Q.dyadic ((2 ^ (fmt.mantissaBits - 1) : Nat) : Int)
          (e + (t-e).toNat + 1)) := by
        simpa [Sign.apply] using hc.2
      have hsum : (e-g).toNat + (t-e).toNat = (t-g).toNat := by
        have hi : ((e-g).toNat : Int) + ((t-e).toNat : Int) = (t-g).toNat := by
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega)]
          omega
        exact_mod_cast hi
      have hsc := scaled_selector_int m (t-e).toNat (e-g).toNat
      have hsel0 : nearestMultipleEven A S = nearestMultipleEven (m : Int) ((2 ^ (t-e).toNat : Nat) : Int) := by
        dsimp [A, S]
        have hsum' : (t-e).toNat + (e-g).toNat = (t-g).toNat := by
          calc
            (t-e).toNat + (e-g).toNat = (e-g).toNat + (t-e).toNat := Nat.add_comm _ _
            _ = (t-g).toNat := hsum
        have hpow : (2 : Int) ^ (t-g).toNat =
            (2 : Int) ^ (t-e).toNat * (2 : Int) ^ (e-g).toNat := by
          rw [← hsum', Int.pow_add]
        rw [hsum'] at hsc
        exact hsc
      have hcastR : (r : Int) = nearestMultipleEven (m : Int) ((2 ^ (t-e).toNat : Nat) : Int) := by
        dsimp [r]
        exact selector_cast_general m (2 ^ (t-e).toNat) (Nat.two_pow_pos _)
      have hsel : nearestMultipleEven A S = (2 ^ fmt.mantissaBits : Nat) := by
        rw [hsel0, ← hcastR]
        exact_mod_cast hc.1
      refine ⟨g, t, A, B, S, hgmin, rfl, rfl, hgt, hA, ?_, ?_, ?_, ?_⟩
      · exact Qeq_trans hqout (by dsimp [B]; exact dyadic_at_lower _ _ _ (by omega))
      · dsimp [B, S]; rw [hsel]
        have hi : ((e + (t-e).toNat + 1)-g).toNat = (t-g).toNat + 1 := by
          rw [Int.toNat_of_nonneg (by omega)]
          have hk : ((t-e).toNat : Int) = t-e := by rw [Int.toNat_of_nonneg (by omega)]
          omega
        rw [hi, Int.pow_succ]
        have hp : 1 ≤ fmt.mantissaBits := by
          simp only [Float.Model.Format.mantissaBits]
          omega
        have hM : fmt.mantissaBits - 1 + 1 = fmt.mantissaBits := Nat.sub_add_cancel hp
        have hpow : (2 : Int) ^ (fmt.mantissaBits - 1) *
            ((2 : Int) ^ (t-g).toNat * 2) =
            ((2 : Int) ^ fmt.mantissaBits) * (2 : Int) ^ (t-g).toNat := by
          calc
            (2 : Int) ^ (fmt.mantissaBits - 1) * ((2 : Int) ^ (t-g).toNat * 2) =
                ((2 : Int) ^ (fmt.mantissaBits - 1) * 2) * (2 : Int) ^ (t-g).toNat := by ac_rfl
            _ = (2 : Int) ^ (fmt.mantissaBits - 1 + 1) * (2 : Int) ^ (t-g).toNat := by
              rw [Int.pow_succ]
            _ = (2 : Int) ^ fmt.mantissaBits * (2 : Int) ^ (t-g).toNat := by
              rw [Nat.sub_add_cancel hp]
        exact hpow
      · dsimp [S]; exact Int.pow_pos (by decide)
      · rfl

open Float.Model

theorem qeq_dyadic_neg (m e : Int) : Q.Eq (-(Q.dyadic m e)) (Q.dyadic (-m) e) := by
  change Q.Eq (Q.neg (Q.dyadic m e)) (Q.dyadic (-m) e)
  unfold Q.Eq Q.neg Q.dyadic
  by_cases h : 0 ≤ e <;> simp [h, Int.neg_mul]

theorem repr_neg (fmt : Format) (z : Q) (hz : ReprQ fmt z) : ReprQ fmt (-z) := by
  rcases hz with ⟨m,e,hm,he,hq⟩
  refine ⟨-m,e, ?_, he, ?_⟩
  · simpa [Int.natAbs_neg] using hm
  · exact Qeq_trans (Qeq_neg hq) (qeq_dyadic_neg m e)

theorem qeq_neg_sub_neg (q z : Q) : Q.Eq ((-q) - (-z)) (-(q-z)) := by
  change Q.Eq (Q.add (Q.neg q) (Q.neg (Q.neg z))) (Q.neg (Q.add q (Q.neg z)))
  unfold Q.Eq Q.add Q.neg
  simp only [Int.neg_neg]
  rw [Int.neg_add]
  simp [Int.neg_mul, Int.mul_neg]

theorem qeq_neg_neg (z : Q) : Q.Eq (-(-z)) z := by
  unfold Q.Eq
  change (-(-z.num)) * (z.den : Int) = z.num * (z.den : Int)
  simp

theorem qeq_of_eq {a b : Q} (h : a = b) : Q.Eq a b := by
  subst b
  unfold Q.Eq
  rfl

theorem qeq_dyadic_pos_neg (m e : Int) :
    Q.Eq (Q.dyadic m e) (-(Q.dyadic (-m) e)) := by
  exact Qeq_trans (Qeq_symm (qeq_neg_neg (Q.dyadic m e)))
    (Qeq_neg (qeq_dyadic_neg m e))

theorem dyadic_pos_neg_eq (m e : Int) :
    Q.dyadic m e = -(Q.dyadic (-m) e) := by
  by_cases h : 0 ≤ e
  · simp only [Q.dyadic, if_pos h]
    change ({ num := m * 2 ^ e.toNat, den := 1, den_pos := Nat.one_pos } : Q) =
      { num := -((-m) * 2 ^ e.toNat), den := 1, den_pos := Nat.one_pos }
    congr 1 <;> try simp [Int.neg_mul]
  · simp only [Q.dyadic, if_neg h]
    change ({ num := m, den := 2 ^ (-e).toNat, den_pos := Nat.two_pow_pos _ } : Q) =
      { num := -(-m), den := 2 ^ (-e).toNat, den_pos := Nat.two_pow_pos _ }
    congr 1 <;> try simp [Int.neg_mul]

theorem qeq_abs_neg (a : Q) : Q.Eq (Q.abs (-a)) (Q.abs a) := by
  change Q.Eq (Q.abs (Q.neg a)) (Q.abs a)
  unfold Q.Eq Q.abs Q.neg
  simp [Int.natAbs_neg]

theorem dist_neg (q z : Q) : Q.Eq (Q.dist (-q) (-z)) (Q.dist q z) := by
  exact Qeq_trans (Qeq_abs (qeq_neg_sub_neg q z)) (qeq_abs_neg (q-z))

theorem tieEven_neg (fmt : Format) (y : Q) (h : TieEven fmt y) : TieEven fmt (-y) := by
  rcases h with ⟨m,e,hcan,hy,hpar⟩
  refine ⟨-m,e, ?_, Qeq_trans (Qeq_neg hy) (qeq_dyadic_neg m e), ?_⟩
  · unfold IsCanonical at hcan ⊢
    simpa [Int.natAbs_neg] using hcan
  · rw [Int.neg_emod]
    omega

theorem isNearest_neg (fmt : Format) (q y : Q)
    (h : IsNearest fmt q y (TieEven fmt)) :
    IsNearest fmt (-q) (-y) (TieEven fmt) := by
  refine ⟨repr_neg fmt y h.repr, ?_, ?_⟩
  · intro z hz
    have hn := h.nearest (-z) (repr_neg fmt z hz)
    have hdz : Q.Eq (Q.dist (-q) z) (Q.dist q (-z)) := by
      exact Qeq_trans (Qeq_symm (Qeq_dist (by rfl) (qeq_neg_neg z)))
        (dist_neg q (-z))
    have hiff := Qle_congr
      (a := Q.dist q y) (a' := Q.dist (-q) (-y))
      (b := Q.dist q (-z)) (b' := Q.dist (-q) z)
      (Qeq_symm (dist_neg q y)) (Qeq_symm hdz)
    exact hiff.mp hn
  · intro hex
    obtain ⟨z, hz, hneq, hdist⟩ := hex
    apply tieEven_neg fmt y
    apply h.tie
    refine ⟨-z, repr_neg fmt z hz, ?_, ?_⟩
    · intro heq
      apply hneq
      have hneg := Qeq_neg heq
      have hdouble : Q.Eq z (-(-z)) := Qeq_symm (qeq_neg_neg z)
      exact Qeq_trans hdouble hneg
    · have hdz : Q.Eq (Q.dist (-q) z) (Q.dist q (-z)) := by
        exact Qeq_trans (Qeq_symm (Qeq_dist (by rfl) (qeq_neg_neg z)))
          (dist_neg q (-z))
      exact Qeq_trans (Qeq_symm hdz)
        (Qeq_trans hdist (dist_neg q y))


open Float.Model

theorem exact_isNearest (fmt : Format) (q : Q) (hq : ReprQ fmt q) :
    IsNearest fmt q q (TieEven fmt) := by
  refine ⟨hq, ?_, ?_⟩
  · intro z hz
    have h0 : (q-q).num = 0 := by
      change q.num * (q.den : Int) + (-q.num) * (q.den : Int) = 0
      rw [Int.neg_mul, Int.add_right_neg]
    show (Q.dist q q).num * (Q.dist q z).den ≤ (Q.dist q z).num * (Q.dist q q).den
    have hz0 : (Q.dist q q).num = 0 := by simp [Q.dist, Q.abs, h0]
    rw [hz0, Int.zero_mul]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · intro hex
    obtain ⟨z, hz, hneq, hdist⟩ := hex
    have h0 : Q.Eq (Q.dist q q) 0 := by
      unfold Q.Eq Q.dist
      have hs : (q-q).num = 0 := by
        change q.num * (q.den : Int) + (-q.num) * (q.den : Int) = 0
        rw [Int.neg_mul, Int.add_right_neg]
      change (q-q).num.natAbs * (0:Q).den = (0:Q).num * (q-q).den
      have hz0 : Q.num (0 : Q) = 0 := rfl
      rw [hs, hz0]
      simp
    exact False.elim (hneq (qeq_of_dist_eq_zero (Qeq_trans hdist h0)))

theorem zero_repr_local (fmt : Format) : ReprQ fmt (0 : Q) := by
  refine ⟨0, fmt.minExponent, ?_, Int.le_refl _, ?_⟩
  · simpa using Nat.two_pow_pos fmt.mantissaBits
  · have hz : Q.num (0 : Q) = 0 := rfl
    have hd : Q.den (0 : Q) = 1 := rfl
    unfold Q.Eq Q.dyadic
    split <;> simp [hz, hd]

theorem target_lower_grid (fmt : Format) (m : Nat) (e t : Int)
    (hm : 0 < m) (ht : t = fmt.targetExponent (totalExponent m e))
    (hte : e < t) (htmin : fmt.minExponent < t) :
    2 ^ (fmt.mantissaBits - 1) * 2 ^ (t-e).toNat ≤ m := by
  have hlog := log_bounds m hm
  have hmax : max ((m.log2 : Int) + 1 + e - fmt.mantissaBits) fmt.minExponent = t := by
    simpa [ht, totalExponent, Float.Model.Format.targetExponent]
  have hminle : fmt.minExponent ≤ (m.log2 : Int) + 1 + e - fmt.mantissaBits := by
    by_cases hxm : (m.log2 : Int) + 1 + e - fmt.mantissaBits ≤ fmt.minExponent
    · have hteqmin : t = fmt.minExponent := by
        rw [← hmax, Int.max_eq_right hxm]
      omega
    · exact Int.le_of_not_le hxm
  have htEq : (m.log2 : Int) + 1 + e - fmt.mantissaBits = t := by
    have hmax : max ((m.log2 : Int) + 1 + e - fmt.mantissaBits) fmt.minExponent = t := by
      simpa [ht, totalExponent, Float.Model.Format.targetExponent]
    rw [Int.max_eq_left hminle] at hmax
    exact hmax
  have hk : ((t-e).toNat : Int) = t-e := by rw [Int.toNat_of_nonneg (by omega)]
  have hmb : 1 ≤ fmt.mantissaBits := by
    simp [Float.Model.Format.mantissaBits]
  have hexpI : (fmt.mantissaBits : Int) - 1 + ((t-e).toNat : Int) ≤ (m.log2 : Int) := by
    have hkI : ((t-e).toNat : Int) = t-e := hk
    omega
  have hexp : fmt.mantissaBits - 1 + (t-e).toNat ≤ m.log2 := by
    exact_mod_cast hexpI
  have hp : 2 ^ (fmt.mantissaBits - 1 + (t-e).toNat) ≤ 2 ^ m.log2 :=
    Nat.pow_le_pow_right (by omega) hexp
  calc
    2 ^ (fmt.mantissaBits - 1) * 2 ^ (t-e).toNat =
        2 ^ (fmt.mantissaBits - 1 + (t-e).toNat) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ m.log2 := hp
    _ ≤ m := hlog.1

theorem target_midpoint_grid (fmt : Format) (m : Nat) (e t g A : Int)
    (hm : 0 < m) (ht : t = fmt.targetExponent (totalExponent m e))
    (hte : e < t) (hg : g = min fmt.minExponent e)
    (hA : A = (m : Int) * (2 : Int) ^ (e-g).toNat) :
    g = t ∨ fmt.minExponent = t ∨
      (2 : Int) ^ (fmt.mantissaBits - 1) * (2 : Int) ^ (t-g).toNat ≤ A := by
  by_cases hmt : fmt.minExponent < t
  · right; right
    have hlow := target_lower_grid fmt m e t hm ht hte hmt
    have hlowI : ((2 ^ (fmt.mantissaBits - 1) * 2 ^ (t-e).toNat : Nat) : Int) ≤ m := by
      exact_mod_cast hlow
    have hp : 0 ≤ (2 : Int) ^ (e-g).toNat := by exact_mod_cast (Nat.zero_le (2 ^ (e-g).toNat))
    have hmul := Int.mul_le_mul_of_nonneg_right hlowI hp
    have hsum : (t-e).toNat + (e-g).toNat = (t-g).toNat := by
      have hi : ((t-e).toNat : Int) + ((e-g).toNat : Int) = (t-g).toNat := by
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        omega
      exact_mod_cast hi
    rw [hA]
    rw [show (2 : Int) ^ (t-g).toNat =
      (2 : Int) ^ (t-e).toNat * (2 : Int) ^ (e-g).toNat by rw [← hsum, Int.pow_add]]
    simpa [Int.natCast_pow, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hmul
  · have hle : t ≤ fmt.minExponent := by omega
    have hge : fmt.minExponent ≤ t := by
      rw [ht, Float.Model.Format.targetExponent]
      exact Int.le_max_right _ _
    have : fmt.minExponent = t := by omega
    exact Or.inr (Or.inl this)







open Float.Model

theorem repr_congr (fmt : Format) {a b : Q} (h : ReprQ fmt a) (hab : Q.Eq a b) : ReprQ fmt b := by
  rcases h with ⟨m,e,hm,he,ha⟩
  exact ⟨m,e,hm,he,Qeq_trans (Qeq_symm hab) ha⟩

theorem tieEven_congr (fmt : Format) {a b : Q} (hab : Q.Eq a b) :
    TieEven fmt a → TieEven fmt b := by
  intro h
  rcases h with ⟨m,e,hc,ha,hpar⟩
  exact ⟨m,e,hc,Qeq_trans (Qeq_symm hab) ha,hpar⟩

theorem isNearest_congr (fmt : Format) {q q' y y' : Q}
    (hq : Q.Eq q q') (hy : Q.Eq y y')
    (h : IsNearest fmt q y (TieEven fmt)) :
    IsNearest fmt q' y' (TieEven fmt) := by
  refine ⟨repr_congr fmt h.repr hy, ?_, ?_⟩
  · intro z hzrepr
    have hdisty : Q.Eq (Q.dist q y) (Q.dist q' y') := Qeq_dist hq hy
    have hdistz : Q.Eq (Q.dist q z) (Q.dist q' z) := Qeq_dist hq (by rfl)
    exact (Qle_congr hdisty hdistz).mp (h.nearest z hzrepr)
  · intro hex
    apply tieEven_congr fmt hy
    apply h.tie
    obtain ⟨z,hz,hneq,hd⟩ := hex
    refine ⟨z,hz,?_,?_⟩
    · intro heq
      apply hneq
      exact Qeq_trans heq hy
    · have hdz : Q.Eq (Q.dist q z) (Q.dist q' z) := Qeq_dist hq (by rfl)
      have hdy : Q.Eq (Q.dist q y) (Q.dist q' y') := Qeq_dist hq hy
      exact Qeq_trans hdz (Qeq_trans hd (Qeq_symm hdy))


open Float.Model
open Float.Model.UnpackedFloat (Sign)

theorem positive_exact_repr (fmt : Format) (m : Nat) (e : Int) (q : Q)
    (hm : 0 < m)
    (hq : valQ (UnpackedFloat.roundWithAccuracy fmt .positive m e .exact) = some q)
    (hte : fmt.targetExponent (totalExponent m e) ≤ e) :
    ReprQ fmt (Q.dyadic (m : Int) e) := by
  have hs := output_shape_signed fmt .positive m e q hm hq
  dsimp at hs
  have hk : (fmt.targetExponent (totalExponent m e) - e).toNat = 0 :=
    Int.toNat_of_nonpos (by omega)
  simp [hk, nearestMultipleEvenNat, Nat.mod_one] at hs
  have hlt : m < 2 ^ fmt.mantissaBits := by
    rcases hs with hz | hn | hc
    · omega
    · exact hn.2.1
    · have heq : m = 2 ^ fmt.mantissaBits := hc.1
      subst m
      have hp : 1 ≤ fmt.mantissaBits := by
        simp only [Float.Model.Format.mantissaBits]
        omega
      have hpow : 0 < 2 ^ fmt.mantissaBits := Nat.two_pow_pos _
      have hlog : (2 ^ fmt.mantissaBits).log2 = fmt.mantissaBits := by
        rw [Nat.log2_eq_iff (Nat.ne_of_gt hpow), Nat.pow_succ]
        omega
      dsimp [totalExponent, Float.Model.Format.targetExponent] at hte
      omega
  exact ⟨m,e,by simpa using hlt,by
    have := Int.le_max_right ((m.log2 : Int) + 1 + e - fmt.mantissaBits) fmt.minExponent
    dsimp [Float.Model.Format.targetExponent] at hte
    omega, by rfl⟩


open Float.Model

theorem selector_interleaving_nearest_even
    (fmt : Format) (q y : Q) (g t A B S : Int)
    (hq : Q.Eq q (Q.dyadic A g))
    (hy : Q.Eq y (Q.dyadic B g))
    (hgt : g ≤ t) (hs : 0 < S)
    (hS : S = (2 : Int) ^ (t-g).toNat)
    (hsel : B = nearestMultipleEven A S * S)
    (hrepr : ReprQ fmt y)
    (hcand : ∀ z, ReprQ fmt z →
      ∃ c d : Int, c.natAbs < 2 ^ fmt.mantissaBits ∧ fmt.minExponent ≤ d ∧ g ≤ d ∧
        Q.Eq z (Q.dyadic (c * (2 : Int) ^ (d-g).toNat) g))
    (hmid : g = t ∨ fmt.minExponent = t ∨
      (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤ A)
    (M E : Int) (hcan : IsCanonical fmt M E)
    (hyME : Q.Eq (Q.dyadic B g) (Q.dyadic M E))
    (hparTransfer : nearestMultipleEven A S % 2 = 0 → M % 2 = 0) :
    IsNearest fmt q y (TieEven fmt) := by
  apply selector_interleaving_nearest_cond fmt q y g t A B S hq hy hgt hs hS hsel hrepr hcand hmid
  intro hex
  obtain ⟨z,hz,hneq,hdist⟩ := hex
  obtain ⟨c,d,hc,hmd,hgd,hcz⟩ := hcand z hz
  have hneqBC : B ≠ c * (2 : Int) ^ (d-g).toNat := by
    intro hBC
    apply hneq
    exact Qeq_trans hcz (Qeq_trans (by rw [hBC]; rfl) (Qeq_symm hy))
  by_cases htd : t ≤ d
  · obtain ⟨j,hj⟩ := dyadic_grid_factor2 c g t d (by omega) htd
    have hdistB : Q.Eq (Q.dist (Q.dyadic A g) (Q.dyadic B g))
        (Q.dyadic ((A-B).natAbs : Int) g) := dist_dyadic A B g
    have hdistC : Q.Eq (Q.dist (Q.dyadic A g)
        (Q.dyadic (c * (2 : Int) ^ (d-g).toNat) g))
        (Q.dyadic ((A-c * (2 : Int) ^ (d-g).toNat).natAbs : Int) g) :=
      dist_dyadic A (c * (2 : Int) ^ (d-g).toNat) g
    have heqdy : Q.Eq (Q.dyadic ((A-c * (2 : Int) ^ (d-g).toNat).natAbs : Int) g)
        (Q.dyadic ((A-B).natAbs : Int) g) := by
      have hczdist := Qeq_dist hq hcz
      have hydist := Qeq_dist hq hy
      exact Qeq_trans (Qeq_symm hdistC)
        (Qeq_trans (Qeq_symm hczdist)
          (Qeq_trans hdist (Qeq_trans hydist hdistB)))
    have heq : (A-B).natAbs =
        (A-c * (2 : Int) ^ (d-g).toNat).natAbs := by
      have heqI := ((dyadic_eq_iff _ _ _).mp heqdy).symm
      exact_mod_cast heqI
    have hpar := selector_tie_even_quotient A S B
      (c * (2 : Int) ^ (d-g).toNat) hs hsel
      (by exact ⟨j, by simpa [hS] using hj⟩) hneqBC heq
    exact ⟨M, E, hcan, Qeq_trans hy hyME, hparTransfer hpar⟩
  · have hdlt : d < t := by omega
    rcases hmid with hgt' | hmin' | hmid'
    · omega
    · omega
    · have hgap := lower_grid_gap2 fmt.mantissaBits c g t d
        (by simp only [Float.Model.Format.mantissaBits]; omega) (by omega) hgd hdlt hc
      have hmidA : (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤ A := hmid'
      have hL : (A-B).natAbs ≤
          (A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs := by
        rw [hsel]
        exact_mod_cast nearestMultipleEven_bound A S
          ((2 : Int) ^ (fmt.mantissaBits - 1)) hs
      have hnonneg1 : 0 ≤ A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := by omega
      have hgapS : c * (2 : Int) ^ (d-g).toNat <
          (2 : Int) ^ (fmt.mantissaBits - 1) * S := by simpa [hS] using hgap
      have hnonneg2 : 0 ≤ A - c * (2 : Int) ^ (d-g).toNat := by
        omega
      have habs1 : ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) =
          A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := by
        exact_mod_cast Int.natAbs_of_nonneg hnonneg1
      have habs2 : ((A - c * (2 : Int) ^ (d-g).toNat).natAbs : Int) =
          A - c * (2 : Int) ^ (d-g).toNat := by
        exact_mod_cast Int.natAbs_of_nonneg hnonneg2
      have hL' : ((A-B).natAbs : Int) ≤
          ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) := by
        exact_mod_cast hL
      have hstrict : (A-B).natAbs <
          (A-c * (2 : Int) ^ (d-g).toNat).natAbs := by
        have hg' : c * (2 : Int) ^ (d-g).toNat <
            (2 : Int) ^ (fmt.mantissaBits - 1) * S := by simpa [hS] using hgap
        have : ((A-B).natAbs : Int) <
            ((A-c * (2 : Int) ^ (d-g).toNat).natAbs : Int) := by
          rw [habs2]
          calc
            ((A-B).natAbs : Int) ≤
                ((A - (2 : Int) ^ (fmt.mantissaBits - 1) * S).natAbs : Int) := hL'
            _ = A - (2 : Int) ^ (fmt.mantissaBits - 1) * S := habs1
            _ < A - c * (2 : Int) ^ (d-g).toNat := by omega
        exact_mod_cast this
      have hdistB : Q.Eq (Q.dist (Q.dyadic A g) (Q.dyadic B g))
          (Q.dyadic ((A-B).natAbs : Int) g) := dist_dyadic A B g
      have hdistC := dist_dyadic A (c * (2 : Int) ^ (d-g).toNat) g
      have hleft := Qeq_dist (by rfl : Q.Eq (Q.dyadic A g) (Q.dyadic A g)) hcz
      have hczdist := Qeq_dist hq hcz
      have hydist := Qeq_dist hq hy
      have heqdy : Q.Eq (Q.dyadic ((A-c * (2 : Int) ^ (d-g).toNat).natAbs : Int) g)
          (Q.dyadic ((A-B).natAbs : Int) g) := by
        exact Qeq_trans (Qeq_symm hdistC)
          (Qeq_trans (Qeq_symm hczdist)
            (Qeq_trans hdist (Qeq_trans hydist hdistB)))
      have heq : (A-B).natAbs =
          (A-c * (2 : Int) ^ (d-g).toNat).natAbs := by
        have heqI := ((dyadic_eq_iff _ _ _).mp heqdy).symm
        exact Int.ofNat_inj.mp heqI
      exfalso
      omega


open Float.Model
open Float.Model.UnpackedFloat (Sign)


open Float.Model

theorem canonical_rounded_normal (fmt : Format) (m r : Nat) (e t : Int)
    (hm : 0 < m) (hrpos : 0 < r) (hrlt : r < 2 ^ fmt.mantissaBits)
    (ht : t = fmt.targetExponent (totalExponent m e)) (hte : e < t)
    (hr : r = nearestMultipleEvenNat m (2 ^ (t-e).toNat)) :
    IsCanonical fmt (r : Int) t := by
  have hlow : (2 ^ (fmt.mantissaBits - 1) : Nat) ≤ r ∨ t = fmt.minExponent := by
    by_cases hmin : t = fmt.minExponent
    · exact Or.inr hmin
    · left
      have hmt : fmt.minExponent < t := by
        have hle : fmt.minExponent ≤ t := by
          rw [ht, Float.Model.Format.targetExponent]
          exact Int.le_max_right _ _
        omega
      have hmgrid := target_lower_grid fmt m e t hm ht hte hmt
      have hsel := selector_lower_nat m (2 ^ (t-e).toNat)
        (2 ^ (fmt.mantissaBits - 1)) (Nat.two_pow_pos _) hmgrid
      rw [← hr] at hsel
      exact_mod_cast hsel
  exact ⟨by exact_mod_cast hrlt, by
    rcases hlow with h | h
    · exact Or.inl h
    · exact Or.inr h⟩


open Float.Model
open Float.Model.UnpackedFloat (Sign)

theorem positive_round_isNearest (fmt : Format) (m : Nat) (e : Int) (q : Q)
    (hm : 0 < m)
    (hq : valQ (UnpackedFloat.roundWithAccuracy fmt .positive m e .exact) = some q) :
    IsNearest fmt (Q.dyadic (m : Int) e) q (TieEven fmt) := by
  obtain ⟨g,t,A,B,S,hgmin,hgdef,htdef,hgt,hA,hqB,hsel,hs,hS⟩ :=
    positive_output_bridge_basic fmt m e q hm hq
  have hshape := output_shape_signed fmt .positive m e q hm hq
  rw [← htdef] at hshape
  by_cases hte : t ≤ e
  · have hrepr := positive_exact_repr fmt m e q hm hq (by rw [← htdef]; exact hte)
    have hk0 : (t-e).toNat = 0 := Int.toNat_of_nonpos (by omega)
    have hq0 : Q.Eq q (Q.dyadic (m : Int) e) := by
      simp [hk0, nearestMultipleEvenNat, Nat.mod_one] at hshape
      rcases hshape with hz | hn | hc
      · omega
      · simpa [Sign.apply] using hn.2.2
      · have hmEq : m = 2 ^ fmt.mantissaBits := by simpa using hc.1
        subst m
        have hp : 1 ≤ fmt.mantissaBits := by
          simp only [Float.Model.Format.mantissaBits]
          omega
        have hpowpos : 0 < 2 ^ fmt.mantissaBits := Nat.two_pow_pos _
        have hlog : (2 ^ fmt.mantissaBits).log2 = fmt.mantissaBits := by
          rw [Nat.log2_eq_iff (Nat.ne_of_gt hpowpos), Nat.pow_succ]
          omega
        rw [htdef] at hte
        simp [totalExponent, Float.Model.Format.targetExponent, hlog] at hte
        omega
    exact isNearest_congr fmt (by rfl) (Qeq_symm hq0)
      (exact_isNearest fmt (Q.dyadic (m : Int) e) hrepr)
  · have hte' : e < t := by omega
    have hteq : e + (t - e).toNat = t := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hAcoeff : A = (m : Int) * (2 : Int) ^ (e-g).toNat := by
      have hlow := dyadic_at_lower (m : Int) e g (by omega)
      have heq : Q.Eq (Q.dyadic ((m : Int) * (2 : Int) ^ (e-g).toNat) g)
          (Q.dyadic A g) := Qeq_trans (Qeq_symm hlow) hA
      have heq' := Qeq_symm heq
      exact (dyadic_eq_iff _ _ _).mp heq'
    have hmid := target_midpoint_grid fmt m e t g A hm htdef hte' hgdef hAcoeff
    have hmidS : g = t ∨ fmt.minExponent = t ∨
        (2 : Int) ^ (fmt.mantissaBits - 1) * S ≤ A := by
      simpa [hS] using hmid
    have hcand := fun z hz => repr_candidate_at_grid2 fmt z g hgmin hz
    rcases hshape with hz | hn | hc
    · have hzero : Q.Eq (Q.dyadic B g) 0 := Qeq_trans (Qeq_symm hqB) hz.2
      have hrepr0 : ReprQ fmt (Q.dyadic B g) :=
        repr_congr fmt (zero_repr_local fmt) (Qeq_symm hzero)
      have hzeroMin : Q.Eq 0 (Q.dyadic 0 fmt.minExponent) := by
        have hz0 : Q.num (0 : Q) = 0 := rfl
        have hd0 : Q.den (0 : Q) = 1 := rfl
        unfold Q.Eq Q.dyadic
        split <;> simp [hz0, hd0]
      have hN := selector_interleaving_nearest_even fmt
        (Q.dyadic (m : Int) e) (Q.dyadic B g) g t A B S hA (by rfl)
        hgt hs hS hsel hrepr0 hcand hmidS 0 fmt.minExponent
        (by unfold IsCanonical; simp [Nat.two_pow_pos]) (Qeq_trans hzero hzeroMin)
        (by intro; simp)
      exact isNearest_congr fmt (by rfl) (Qeq_symm hqB) hN
    · let rN : Nat := nearestMultipleEvenNat m (2 ^ (t-e).toNat)
      let r : Int := (rN : Int)
      have hrpos : 0 < rN := hn.1
      have hrt : e + (t-e).toNat = t := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      have hqr : Q.Eq q (Q.dyadic r t) := by
        have hh := hn.2.2
        simp only [Sign.apply] at hh
        rw [hteq] at hh
        simpa [r] using hh
      have hscale : Q.Eq (Q.dyadic r t) (Q.dyadic (r*S) g) := by
        have hh := dyadic_at_lower r t g hgt
        simpa [hS, Int.mul_assoc] using hh
      have hbr : Q.Eq (Q.dyadic B g) (Q.dyadic (r*S) g) :=
        Qeq_trans (Qeq_symm hqB) (Qeq_trans hqr hscale)
      have hBcoeff : B = r*S := (dyadic_eq_iff _ _ _).mp hbr
      have hquot : nearestMultipleEven A S = r := by
        apply Int.eq_of_mul_eq_mul_right (by omega : S ≠ 0)
        calc
          nearestMultipleEven A S * S = B := hsel.symm
          _ = r*S := hBcoeff
      have hcan : IsCanonical fmt r t := by
        apply canonical_rounded_normal fmt m rN e t hm hrpos hn.2.1
          htdef hte' (by rfl)
      rcases hcan with ⟨hrbound, hrcanon⟩
      have hyME : Q.Eq (Q.dyadic B g) (Q.dyadic r t) :=
        Qeq_trans hbr (Qeq_symm hscale)
      have hreprN : ReprQ fmt (Q.dyadic B g) := ⟨r,t,hrbound,by
        rw [htdef, Float.Model.Format.targetExponent]
        exact Int.le_max_right _ _,hyME⟩
      have hN := selector_interleaving_nearest_even fmt
        (Q.dyadic (m : Int) e) (Q.dyadic B g) g t A B S hA (by rfl)
        hgt hs hS hsel hreprN hcand hmidS r t ⟨hrbound, hrcanon⟩ hyME
        (by intro hp; rw [← hquot]; exact hp)
      exact isNearest_congr fmt (by rfl) (Qeq_symm hqB) hN
    · let M : Nat := 2 ^ (fmt.mantissaBits - 1)
      let MI : Int := (M : Int)
      have hp : 1 ≤ fmt.mantissaBits := by
        simp only [Float.Model.Format.mantissaBits]
        omega
      have hrt : e + (t-e).toNat = t := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      have hqr : Q.Eq q (Q.dyadic MI (t+1)) := by
        have hh := hc.2
        simp only [Sign.apply] at hh
        rw [hteq] at hh
        simpa [M, MI] using hh
      have hscale : Q.Eq (Q.dyadic MI (t+1))
          (Q.dyadic (MI * S * 2) g) := by
        have hh := dyadic_at_lower MI (t+1) g (by omega)
        have hpow : (2 : Int) ^ ((t+1)-g).toNat =
            (2 : Int) ^ (t-g).toNat * 2 := by
          have hi : (t+1-g).toNat = (t-g).toNat + 1 := by
            have hi' : ((t+1-g).toNat : Int) = (t-g).toNat + 1 := by
              rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
              omega
            exact_mod_cast hi'
          rw [hi, Int.pow_succ]
        rw [hpow] at hh
        simpa [hS, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hh
      have hbr : Q.Eq (Q.dyadic B g) (Q.dyadic (MI*S*2) g) :=
        Qeq_trans (Qeq_symm hqB) (Qeq_trans hqr hscale)
      have hyME : Q.Eq (Q.dyadic B g) (Q.dyadic MI (t+1)) :=
        Qeq_trans hbr (Qeq_symm hscale)
      have hBcoeff : B = MI*S*2 := (dyadic_eq_iff _ _ _).mp hbr
      have hquot : nearestMultipleEven A S = MI*2 := by
        apply Int.eq_of_mul_eq_mul_right (by omega : S ≠ 0)
        calc
          nearestMultipleEven A S * S = B := hsel.symm
          _ = MI*S*2 := hBcoeff
          _ = (MI*2)*S := by simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have hcan : IsCanonical fmt MI (t+1) := by
        unfold IsCanonical
        constructor
        · dsimp [MI, M]
          have hlt : fmt.mantissaBits - 1 < fmt.mantissaBits := by
            simp only [Float.Model.Format.mantissaBits]
            omega
          have hn : (2 ^ (fmt.mantissaBits - 1) : Nat) <
              2 ^ fmt.mantissaBits := Nat.pow_lt_pow_right (by omega) hlt
          exact_mod_cast hn
        · left
          dsimp [MI, M]
          exact_mod_cast (Nat.le_refl (2 ^ (fmt.mantissaBits - 1)))
      rcases hcan with ⟨hMIbound, hMIcanon⟩
      have hreprC : ReprQ fmt (Q.dyadic B g) := ⟨MI,t+1,hMIbound,by
        rw [htdef, Float.Model.Format.targetExponent]
        omega,hyME⟩
      have hN := selector_interleaving_nearest_even fmt
        (Q.dyadic (m : Int) e) (Q.dyadic B g) g t A B S hA (by rfl)
        hgt hs hS hsel hreprC hcand hmidS MI (t+1) ⟨hMIbound, hMIcanon⟩ hyME
        (by
          intro _
          have hp2 : 2 ≤ fmt.mantissaBits := by
            have hp0 := fmt.hm
            simp only [Float.Model.Format.mantissaBits]
            omega
          have hexp : fmt.mantissaBits - 1 = (fmt.mantissaBits - 2) + 1 := by omega
          have hdNat : 2 ∣ 2 ^ (fmt.mantissaBits - 1) := by
            refine ⟨2 ^ (fmt.mantissaBits - 2), ?_⟩
            rw [hexp, Nat.pow_succ]
            ac_rfl
          apply Int.emod_eq_zero_of_dvd
          dsimp [MI, M]
          exact_mod_cast hdNat)
      exact isNearest_congr fmt (by rfl) (Qeq_symm hqB) hN


open Float.Model
open Float.Model.UnpackedFloat (Sign)

theorem roundWithAccuracy_negative_valQ (fmt : Format) (m : Nat) (e : Int) (q : Q)
    (hq : valQ (UnpackedFloat.roundWithAccuracy fmt .negative m e .exact) = some q) :
    ∃ qp : Q,
      valQ (UnpackedFloat.roundWithAccuracy fmt .positive m e .exact) = some qp ∧
      Q.Eq q (-qp) := by
  let u := UnpackedFloat.shiftToTargetExponent fmt
      (UnpackedFloat.shiftToTargetExponent fmt m e .exact).fst.roundedMantissa
      (UnpackedFloat.shiftToTargetExponent fmt m e .exact).snd .exact
  by_cases hz : u.fst.mantissa = 0
  · simp [UnpackedFloat.roundWithAccuracy, valQ, Sign.apply, u, hz] at hq
    refine ⟨0, ?_, ?_⟩
    · simpa [UnpackedFloat.roundWithAccuracy, valQ, Sign.apply, u, hz]
    · have hq0 : q = (0 : Q) := by simpa using hq.symm
      subst q
      exact Qeq_symm (qeq_neg_neg (0 : Q))
  · simp [UnpackedFloat.roundWithAccuracy, valQ, Sign.apply, u, hz] at hq
    refine ⟨-q, ?_, ?_⟩
    · cases hq
      have hd := congrArg (fun x : Q => some x)
        (dyadic_pos_neg_eq (u.fst.mantissa : Int) u.snd)
      simpa [UnpackedFloat.roundWithAccuracy, valQ, Sign.apply, u, hz] using hd
    · exact Qeq_symm (qeq_neg_neg q)


open Float.Model
open Float.Model.UnpackedFloat (Sign)

theorem roundWithAccuracy_isNearest : RoundWithAccuracyIsNearest := by
  intro fmt s m e q hm hq
  cases s with
  | positive =>
      exact positive_round_isNearest fmt m e q hm hq
  | negative =>
      obtain ⟨qp,hqp,hqneg⟩ := roundWithAccuracy_negative_valQ fmt m e q hq
      have hp := positive_round_isNearest fmt m e qp hm hqp
      have hn := isNearest_neg fmt (Q.dyadic (m : Int) e) qp hp
      have hsign : Sign.negative.apply (m : Nat) = -(m : Int) := by rfl
      have hinput : Q.Eq (-(Q.dyadic (m : Int) e))
          (Q.dyadic (Sign.negative.apply (m : Nat)) e) := by
        simpa [hsign] using qeq_dyadic_neg (m : Int) e
      have hactual : Q.Eq (-qp) q := Qeq_symm hqneg
      exact isNearest_congr fmt hinput hactual hn

#print axioms roundWithAccuracy_isNearest


end LeanModels.SoftFloat
