import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.generate_if_const_fn_f5.agree
open LeanModels.Sv
load_design_sv2 generateIfConstFnF5 from
  "Examples/system-verilog/sem2/generate_if_const_fn_f5/gen_if_const_fn_demo.sv.json"
#guard generateIfConstFnF5.pdesign.crossCheckFull.1 == []
#guard match generateIfConstFnF5.pdesign.instantiateE2Scalar [2] 80 with
  | .ok _ => true
  | _ => false
#guard match generateIfConstFnF5.pdesign.instantiateE2Scalar [1] 80 with
  | .unsupported msg => msg == "Resize:target-narrower-than-expression"
  | _ => false
end Examples.«system-verilog».sem2.generate_if_const_fn_f5.agree
