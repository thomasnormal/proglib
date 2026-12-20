import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.constant_function_selects_e

open LeanModels.Sv

/-! Canonical E admits the dynamic indexed part-select in the constant
function body. The next unsupported constant-context operation is the
package aggregate member read in `cap`. -/
/--
error: load_design_sv2: 'Examples/system-verilog/sem2/constant_function_selects_e/constant_function_selects_e.sv.json' REFUSED — our defaults elaboration disagrees with the envelope's `resolved` metadata (Lean vs slang differential):
  localparam 'CAP': constant function 'cap': package aggregate 'constant_select_types::IMPLEMENTED' in a constant context
-/
#guard_msgs (whitespace := lax) in
load_design_sv2 constantFunctionSelects from
  "Examples/system-verilog/sem2/constant_function_selects_e/constant_function_selects_e.sv.json"

end Examples.«system-verilog».sem2.constant_function_selects_e
