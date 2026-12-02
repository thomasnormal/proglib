import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.generate_if_const_fn_containment

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 containment from
  "Examples/system-verilog/sem2/generate_if_const_fn_containment/generate_if_const_fn_containment.sv.json"

#guard match (containment.sem 0).processes.toList with
  | [Process2.unsupported "Instantiate" msg] =>
      msg == "generate if: function call under generate guard operator"
  | _ => false
#guard match containment.e 0 with
  | .unsupported msg => msg == "generate if: function call under generate guard operator"
  | _ => false
#guard match PDesign.instantiateCoreMem containment.pdesign [0] with
  | .unsupported msg => msg == "generate if: function call under generate guard operator"
  | _ => false

end Examples.«system-verilog».sem2.generate_if_const_fn_containment
