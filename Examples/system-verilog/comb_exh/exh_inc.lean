import LeanModels.Sv.Ingest2
import LeanModels.Sv.CombExhaustiveTactic
import Examples.«system-verilog».comb_exh.statement

/-!
# A 256-arm plain case through sv_exhaustive

1. Increment contract. For every known eight-bit input x, y is the low
   eight bits of x + 1. In particular 255 wraps to zero.

The case size matters here. Repeating the literal summary in every closed
check exhausted the compiler's recursion depth at this size. The task
computes its result arithmetically, independently of the case entries.

Icarus Verilog 13.0 and Xcelium 26.09-s001 agree on all 256 known inputs
and the default arm for all x, all z, 1x000000 and 0000000z. The latter
four rows check the simulator behaviour of a plain case (IEEE 1800-2023
§12.5) and lie outside the known-input theorem.
-/

namespace Examples.«system-verilog».comb_exh.exh_inc
open LeanModels.Sv Examples.«system-verilog».comb_exh.statement

load_design_sv2 design from "Examples/system-verilog/comb_exh/inc_table.sv.json"

def incr : SvGolf.CombTask where
  inRange N := N = 0
  inputs _ := [("x", 8)]
  outputs _ := [("y", 8)]
  fn _ := fun (x, ()) => (x + 1, ())

/-- The increment contract in item 1 above, including the wrap at 255. -/
theorem increment : incr.StatementFixed design.sem := by sv_exhaustive

/-- info: 'Examples.«system-verilog».comb_exh.exh_inc.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms increment

end Examples.«system-verilog».comb_exh.exh_inc
