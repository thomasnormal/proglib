import LeanModels.Sv.Ingest2
import LeanModels.Sv.Param2

namespace Examples.«system-verilog».sem2.w6_param_target

open LeanModels.Sv

load_design_sv2 q18 from
  "Examples/system-verilog/sem2/w6_param_target/q18_param_target_xor.sv.json"
load_design_sv2 q36 from
  "Examples/system-verilog/sem2/w6_param_target/q36_param_target_sig.sv.json"

def refusal : String := "Resize:target-narrower-than-expression"

#guard match PDesign.instantiateE2Scalar q18.pdesign [16] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateE2Scalar q18.pdesign [8] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateE2Scalar q18.pdesign [32] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateE2Scalar q36.pdesign [16] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateE2Scalar q36.pdesign [8] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateE2Scalar q36.pdesign [32] with
  | .ok _ => true
  | .unsupported _ | .timeout => false

end Examples.«system-verilog».sem2.w6_param_target
