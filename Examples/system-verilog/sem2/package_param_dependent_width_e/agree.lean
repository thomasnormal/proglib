import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.package_param_dependent_width_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 p from
  "Examples/system-verilog/sem2/package_param_dependent_width_e/package_param_dependent_width_e.sv.json"
#guard p.pdesign.others == []
#guard match p.e with
  | .ok E => E.scalarWidth? "x" == some 8 && E.scalarWidth? "y" == some 8
  | _ => false
#guard match PDesign.instantiateCoreMem p.pdesign [] with
  | .ok _ => true
  | _ => false
end Examples.«system-verilog».sem2.package_param_dependent_width_e
