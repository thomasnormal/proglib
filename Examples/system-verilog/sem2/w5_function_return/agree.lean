import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.w5_function_return

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 w5 from
  "Examples/system-verilog/sem2/w5_function_return/w5_function_return.sv.json"

def refusal : String := "FunctionReturn:signed-operand-width"

#guard match PDesign.instantiateCoreMem w5.pdesign [] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.w5_function_return
