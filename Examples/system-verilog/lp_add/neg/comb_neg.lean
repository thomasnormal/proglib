import LeanModels.Sv.Ingest2
import LeanModels.Sv.CombViewTactic

/-!
# Localparam boundary tests

One-localparam variants of a plain ripple adder (the `.sv` files and the envelopes the extractor
made from them are in this directory; a fifth, `S = N << 1`, is read since the localparams have the shifts
of an `int`, and is now `lp_shift/lp_shl.sv`). The localparam is unused: it is refused by what it IS, not by
where it is read. Each refusal is a message of the tactic naming the localparam and the reason, never a
Lean elaboration error. The fixed packed `lp_logic` value is retained for constant expressions but is not
treated as a signed-32 `int` agreement name:

* `lp_divvar` `localparam integer H = N / N;` — a division by a non-literal;
* `lp_intdiv` `localparam int H = (N + 1) / 2;` — a 2-STATE `int` initialised by `/`: the elaborated
  design squashes it (`Squash2`). It is READ now (no longer a negative case): the instantiation evaluates the squashed
  INT-class operand exactly as it evaluates an `integer`'s (`evalIntTarget`), both wrap at 2^31, and the summary's
  agreement with it (`hag`) is checked under the range premise, as for `lp_add.sv` (`lp_intdiv_comb` below);
* `lp_mulvar` `localparam integer Q = N * N;` — a product of two non-literals (not linear);
* `lp_logic`  `localparam logic [7:0] K = 8'd3;` — a fixed packed value outside the signed-32 agreement class.
-/

open LeanModels.Sv LeanModels.Sv.CombView

namespace Examples.«system-verilog».lp_add.neg

load_design_sv2 lp_divvar from "Examples/system-verilog/lp_add/neg/lp_divvar.sv.json"
load_design_sv2 lp_intdiv from "Examples/system-verilog/lp_add/neg/lp_intdiv.sv.json"
load_design_sv2 lp_mulvar from "Examples/system-verilog/lp_add/neg/lp_mulvar.sv.json"
load_design_sv2 lp_logic from "Examples/system-verilog/lp_add/neg/lp_logic.sv.json"

/-! A concrete nonzero divisor exercises the exact localparam evaluator. -/
example : CombDesign (lp_divvar.sem 11) := by
  sv_structure
  all_goals (intros; omega)

/-! Division by zero remains a named refusal. -/
/--
error: sv_structure: the parameter stage (`paramEnv2`) of this design could not be evaluated at a symbolic parameter: the instantiation refuses this design at these parameters: localparam 'H': division by zero
-/
#guard_msgs (whitespace := lax) in
example : CombDesign (lp_divvar.sem 0) := by
  sv_structure

/-- The squashed 2-state `int` `H = (N + 1) / 2` is read through its operand (the range premise keeps `N + 1` an `int`). -/
theorem lp_intdiv_comb (N : Nat) (hN : 1 ≤ N) (hR : (N : Int) < 2147483647) : CombDesign (lp_intdiv.sem N) := by
  sv_structure
  all_goals (intros; omega)

/--
error: sv_structure: outside the supported fragment — localparam `Q`: a product of two non-constant factors is outside the v1 fragment (`*` needs an integer-literal factor, so that the obligations stay linear)
-/
#guard_msgs (whitespace := lax) in
example (N : Nat) (hN : 1 ≤ N) : CombDesign (lp_mulvar.sem N) := by
  sv_structure?

theorem lp_logic_comb (N : Nat) (hN : 1 ≤ N) (hR : (N : Int) < 2147483648) : CombDesign (lp_logic.sem N) := by
  sv_structure
  all_goals (intros; omega)

end Examples.«system-verilog».lp_add.neg
