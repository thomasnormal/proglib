import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.package_array_function_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
#guard_msgs (drop error) in
load_design_sv2 packageArrayFunction from
  "Examples/system-verilog/sem2/package_array_function_e/package_array_function_e.sv.json"
end Examples.«system-verilog».sem2.package_array_function_e.agree
