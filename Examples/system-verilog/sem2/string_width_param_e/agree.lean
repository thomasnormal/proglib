import LeanModels.Sv.Ingest2

-- This source-shaped fixture is a loader-boundary receipt.  The ordinary
-- canonical-E loader must reject the parameter-dependent packed declaration
-- with its exact differential diagnostic.
/--
error: load_design_sv2: 'Examples/system-verilog/sem2/string_width_param_e/string_width_param_e.sv.json' REFUSED — our defaults elaboration disagrees with the envelope's `resolved` metadata (Lean vs slang differential):
  decl 'y': unbound parameter 'MODE'
-/
#guard_msgs (whitespace := lax) in
load_design_sv2 string_width_param_e from "Examples/system-verilog/sem2/string_width_param_e/string_width_param_e.sv.json"
