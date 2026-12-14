import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.constant_function_pkg_array_struct_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
#guard_msgs (drop error) in
load_design_sv2 constantFunctionPkgArrayStruct from
  "Examples/system-verilog/sem2/constant_function_pkg_array_struct_e/constant_function_pkg_array_struct_e.sv.json"
end Examples.«system-verilog».sem2.constant_function_pkg_array_struct_e.agree
