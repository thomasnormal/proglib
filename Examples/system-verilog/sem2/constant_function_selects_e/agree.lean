import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.constant_function_selects_e

open LeanModels.Sv

/-! Canonical E refuses the dynamic indexed part-select in the constant
function body rather than lowering it to a different constant evaluator. -/
/--
error: load_design_sv2: 'Examples/system-verilog/sem2/constant_function_selects_e/constant_function_selects_e.sv.json' REFUSED — our defaults elaboration disagrees with the envelope's `resolved` metadata (Lean vs slang differential):
  localparam 'WORDS': constant function 'words': unsupported node 'RangeSelectExpression:dynamic-indexed' in a constant context
-/
#guard_msgs (whitespace := lax) in
load_design_sv2 constantFunctionSelects from
  "Examples/system-verilog/sem2/constant_function_selects_e/constant_function_selects_e.sv.json"

end Examples.«system-verilog».sem2.constant_function_selects_e
