import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

/-! W2 containment receipt. IEEE 1800-2023 §§6.11 and 11.8 require the
signed source extension to survive conversion into a widened two-state signed
target. The current width bridge loses that signedness at parameter overrides.
-/
namespace Examples.«system-verilog».sem2.w2_bit_signed_width
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 d22 from "Examples/system-verilog/sem2/w2_bit_signed_width/c17_bit2.sv.json"
load_design_sv2 d23 from "Examples/system-verilog/sem2/w2_bit_signed_width/c17_bit2p.sv.json"
def refusal : String := "Resize:bit-signed-width"
#guard match PDesign.instantiateE2Scalar d22.pdesign [4] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateE2Scalar d22.pdesign [40] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateE2Scalar d22.pdesign [70] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateCoreMem d23.pdesign [4] with
  | .ok _ => true
  | .unsupported _ | .timeout => false
#guard match PDesign.instantiateCoreMem d23.pdesign [40] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
#guard match PDesign.instantiateCoreMem d23.pdesign [70] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false
end Examples.«system-verilog».sem2.w2_bit_signed_width
