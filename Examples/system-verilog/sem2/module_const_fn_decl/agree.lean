import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.module_const_fn_decl
open LeanModels.Sv
load_design_sv2 moduleConstFnDecl from
  "Examples/system-verilog/sem2/module_const_fn_decl/module_const_fn_decl.sv.json"

#guard moduleConstFnDecl.pdesign.crossCheck == []
#guard moduleConstFnDecl.pdesign.functions.length == 1
#guard match moduleConstFnDecl.pdesign.instantiateFunctions2 [] with
  | .ok d => d.decls.toList.any (fun dc => dc.name == "y" && dc.width == 8)
  | _ => false
#guard match moduleConstFnDecl.pdesign.instantiateFunctions2 [] with
  | .ok d => d.processes.toList.any (fun p =>
      match p with
      | .assign _ (.lit v) => v.toNat? == some 8
      | _ => false)
  | _ => false
end Examples.«system-verilog».sem2.module_const_fn_decl
