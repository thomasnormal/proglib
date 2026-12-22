/-
# SoftFloat, layer 2 — finite multiplication correctness

This module closes the finite multiplication leaf after the exact-input
rounding theorem. Special values remain outside this statement because the
multiplier specification records them separately.
-/
import LeanModels.SoftFloat.Mul
import LeanModels.SoftFloat.RoundWithAccuracy

namespace LeanModels.SoftFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign)

/-- IEEE 754 finite multiplication is nearest-even on the exact dyadic product. -/
theorem mul_correct (fmt : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat)
    (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (qr : Q)
    (hr : valQ (UnpackedFloat.mul fmt (.finite s₁ m₁ e₁ h₁)
      (.finite s₂ m₂ e₂ h₂)) = some qr) :
    IsNearest fmt (exactMul s₁ s₂ m₁ m₂ e₁ e₂) qr (TieEven fmt) := by
  exact mul_correct_of roundWithAccuracy_isNearest fmt s₁ s₂ m₁ m₂ e₁ e₂ h₁ h₂ qr hr

#print axioms mul_correct

end LeanModels.SoftFloat
