import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.constant_function_decl
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 constantFunctionDecl
  from "Examples/system-verilog/sem2/constant_function_decl/constant_function_decl.sv.json"

def outputAt : Res String := do
  let d ← PDesign.instantiateCoreMem constantFunctionDecl.pdesign []
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

#guard outputAt == .ok "00001000"

end Examples.«system-verilog».sem2.constant_function_decl
