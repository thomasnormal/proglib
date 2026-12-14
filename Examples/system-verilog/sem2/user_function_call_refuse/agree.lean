import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.user_function_call_refuse
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 userFunctionCallRefuse from
  "Examples/system-verilog/sem2/user_function_call_refuse/user_function_call_refuse.sv.json"

def refusal : Res Unit := do
  let d ← userFunctionCallRefuse.e
  let _ ← d.initialState
  .ok ()

#guard match refusal with
  | .unsupported msg => msg == "unsupported expression 'CallExpression:user-function'"
  | _ => false

end Examples.«system-verilog».sem2.user_function_call_refuse
