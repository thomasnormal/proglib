import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.cast_constant

open LeanModels.Sv LeanModels.Sv.Kernel

#guard_msgs (drop error) in
load_design_sv2 castConstant from
  "Examples/system-verilog/sem2/cast_constant/cast_constant.sv.json"

end Examples.«system-verilog».sem2.cast_constant
