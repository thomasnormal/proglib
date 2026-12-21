import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.aggregate_constant_context_e
open LeanModels.Sv
/-! Canonical E must refuse the package aggregate element used by a constant function
rather than silently evaluating a different expression. -/
/--
error: load_design_sv2: 'Examples/system-verilog/sem2/aggregate_constant_context_e/aggregate_constant_context_e.sv.json' REFUSED — our defaults elaboration disagrees with the envelope's `resolved` metadata (Lean vs slang differential):
  localparam 'VALUE': constant function 'select_mask': package aggregate 'aggregate_constant_context_e_pkg::MASK' in a constant context
-/
#guard_msgs (whitespace := lax) in
load_design_sv2 aggregateConstantContext
  from "Examples/system-verilog/sem2/aggregate_constant_context_e/aggregate_constant_context_e.sv.json"
end Examples.«system-verilog».sem2.aggregate_constant_context_e
