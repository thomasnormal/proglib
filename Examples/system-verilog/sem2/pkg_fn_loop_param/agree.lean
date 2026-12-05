import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.pkg_fn_loop_param
open LeanModels.Sv
load_design_sv2 neutralRegister from
  "Examples/system-verilog/sem2/pkg_fn_loop_param/pkg_fn_loop_param.sv.json"

#guard neutralRegister.pdesign.hasRuntimeFunctionCalls == false
#guard match neutralRegister.pdesign.instantiate2 [8] with
  | .ok d => d.decls.toList.any (fun dc => dc.name == "q" && dc.width == 8)
  | _ => false
#guard match neutralRegister.sem 8 |>.decls.toList.find? (fun dc => dc.name == "q") with
  | some dc => dc.width == 8
  | none => false
end Examples.«system-verilog».sem2.pkg_fn_loop_param
