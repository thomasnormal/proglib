import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.wall_function_constant_context
open LeanModels.Sv

load_design_sv2 wallFunctionConstantContext
  from "Examples/system-verilog/sem2/wall_function_constant_context/wall_function_constant_context.sv.json"

def widthAt (x : Int) : Res Nat := do
  let d ← PDesign.instantiateE2Scalar wallFunctionConstantContext.pdesign [x]
  match d.decls.toList.find? (fun decl => decl.name == "q") with
  | some decl => .ok decl.width
  | none => .unsupported "missing q declaration"

#guard wallFunctionConstantContext.pdesign.functions.length == 1
#guard widthAt 7 == .ok 7

end Examples.«system-verilog».sem2.wall_function_constant_context
