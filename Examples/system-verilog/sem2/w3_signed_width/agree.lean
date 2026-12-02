import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.w3_signed_width
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 c01 from "Examples/system-verilog/sem2/w3_signed_width/c01_same_ss.sv.json"
load_design_sv2 c01p from "Examples/system-verilog/sem2/w3_signed_width/c01_same_ssp.sv.json"
def refusal : String := "Resize:signed-width"
#guard match PDesign.instantiateE2Scalar c01.pdesign [8] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateE2Scalar c01.pdesign [40] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateE2Scalar c01.pdesign [70] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateCoreMem c01p.pdesign [8] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateCoreMem c01p.pdesign [40] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateCoreMem c01p.pdesign [70] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
end Examples.«system-verilog».sem2.w3_signed_width
