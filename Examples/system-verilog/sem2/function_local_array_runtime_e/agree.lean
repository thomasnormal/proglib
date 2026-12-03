import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.function_local_array_runtime_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 functionLocalArrayRuntimeE from
  "Examples/system-verilog/sem2/function_local_array_runtime_e/function_local_array_runtime_e.sv.json"
#guard match functionLocalArrayRuntimeE.pdesign.functions[0]?.map (·.stmts) with
  | some (some (_ :: _)) => true
  | _ => false
#guard match PDesign.instantiateCoreMem functionLocalArrayRuntimeE.pdesign [] with
  | .ok _ => true
  | _ => false
end Examples.«system-verilog».sem2.function_local_array_runtime_e
