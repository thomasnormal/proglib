import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.param_dep_width_cast_const

/- The loader refuses this source-shaped localparam because its size cast is
   parameter-dependent; the refusal is intentionally loud and pinned here. -/
#guard_msgs (drop error) in
load_design_sv2 paramDepWidthCastConst
  from "Examples/system-verilog/sem2/param_dep_width_cast_const/param_dep_width_cast_const.sv.json"

/-- error: Unknown identifier `paramDepWidthCastConst` -/
#guard_msgs (whitespace := lax) in
#check paramDepWidthCastConst

end Examples.«system-verilog».sem2.param_dep_width_cast_const
