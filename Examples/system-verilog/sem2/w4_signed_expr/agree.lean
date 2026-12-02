import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.w4_signed_expr
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 c13 from "Examples/system-verilog/sem2/w4_signed_expr/c13_ssys_expr.sv.json"
load_design_sv2 c13p from "Examples/system-verilog/sem2/w4_signed_expr/c13_ssys_exprp.sv.json"
def refusal : String := "Resize:signed-expression-width"
#guard match PDesign.instantiateE2Scalar c13.pdesign [4] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateE2Scalar c13.pdesign [40] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateE2Scalar c13.pdesign [70] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateCoreMem c13p.pdesign [4] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateCoreMem c13p.pdesign [40] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateCoreMem c13p.pdesign [70] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
end Examples.«system-verilog».sem2.w4_signed_expr
