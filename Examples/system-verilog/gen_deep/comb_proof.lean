import Examples.«system-verilog».gen_deep.gen
import LeanModels.Sv.CombViewTactic

/-!
# `sv_structure` on generate loops nested three deep (`Examples/system-verilog/gen_deep`)

The obligations quantify each site's indices outermost first (`∀ i, 0 ≤ i → i < N → ∀ j, … → ∀ k, …`), an inner bound
read at the valuation of the loops around it (`k < i + j`); the cells of the 2-D arrays are row-major offsets
(`sv_rowmajor`), and `omega` closes what is left.

Build: `lake build Examples.«system-verilog».gen_deep.comb_proof`.
-/

open LeanModels.Sv LeanModels.Sv.CombView
open Examples.«system-verilog».gen_deep.gen

namespace Examples.«system-verilog».gen_deep.comb_proof

/-- The left label `3*N-1` of the inner dimension of `t` must fit in a
signed 32-bit integer (IEEE 1800-2023 §§6.11, 7.4 and 11.6–11.8). -/
theorem gen_deep_geometry (N : Nat) (hN : 1 ≤ N) (hr : N ≤ 715827882) :
    gen_deep.pdesign.semGeometry [] [Int.ofNat N] = .ok () := by
  sv_packed_local_geometry gen_deep.pdesign

-- At the next point the label wraps from 2147483648 to -2147483648.
example : ¬ CombDesign (gen_deep.sem 715827883) := by
  exact errorDesign_not_comb _ _

/-- One driver per bit and every window in range at points with matching geometry. -/
theorem gen_deep_comb (N : Nat) (hN : 1 ≤ N) (hR : (N : Int) < 2147483648)
    (hGeom : gen_deep.pdesign.semGeometry [] [Int.ofNat N] = .ok ()) :
    CombDesign (gen_deep.sem N) := by
  sv_structure
  all_goals (intros; first | omega | (sv_rowmajor; (try simp only [true_and]); omega))

/-- The rank: the copies in `t` first, then the ANDs `d` (`g_col`, position 1), then `y` (`g_row`, position 1). -/
theorem gen_deep_acyclic (N : Nat) (hN : 1 ≤ N) (hR : (N : Int) < 2147483648) : Acyclic (gen_deep.sem N) := by
  by_cases hGeom : gen_deep.pdesign.semGeometry [] [Int.ofNat N] = .ok ()
  case neg => exact PDesign.acyclic_of_geometry_failure hGeom
  sv_structure (lexRank := fun
    | .fam "g_col" 1 [_, _] => (1, 0, 0)
    | .fam "g_row" 1 [_] => (2, 0, 0)
    | _ => (0, 0, 0))
  all_goals (intros; first | omega | (sv_rowmajor; (try simp only [true_and]); omega))

/--
info: 'Examples.«system-verilog».gen_deep.comb_proof.gen_deep_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gen_deep_comb

/--
info: 'Examples.«system-verilog».gen_deep.comb_proof.gen_deep_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gen_deep_acyclic

end Examples.«system-verilog».gen_deep.comb_proof
