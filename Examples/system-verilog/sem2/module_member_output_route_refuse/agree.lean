import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.module_member_output_route_refuse
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 moduleMemberOutputRouteRefuse from
  "Examples/system-verilog/sem2/module_member_output_route_refuse/module_member_output_route_refuse.sv.json"
def firstStep : Res Unit := do
  let d ← PDesign.instantiateCoreMem moduleMemberOutputRouteRefuse.pdesign []
  let _ ← d.step d.initial []
  .ok ()
#guard match firstStep with
  | .unsupported msg => msg == "Instance: module instance 'u' of 'module_member_output_route_child' outside the canonical E memory route"
  | _ => false
end Examples.«system-verilog».sem2.module_member_output_route_refuse
