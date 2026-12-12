import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.constant_function_decl_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 constantFunctionDecl
  from "Examples/system-verilog/sem2/constant_function_decl_e/constant_function_decl_e.sv.json"
def outputs : Res (List String) := do
  let d ← constantFunctionDecl.e
  let rows ← runCoreMemRows d d.initial [[]]
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "y"))
#guard match constantFunctionDecl.e with
  | .ok d => d.scalar.decls.toList.any (fun x => x.name == "y" && x.width == 8)
  | _ => false
#guard outputs == .ok ["00001000"]
end Examples.«system-verilog».sem2.constant_function_decl_e
