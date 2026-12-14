import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.constant_function_selects_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 constantFunctionSelects from
  "Examples/system-verilog/sem2/constant_function_selects_e/constant_function_selects_e.sv.json"

def outputs : Res (List String) := do
  let d ← constantFunctionSelects.e 3
  let initial ← d.initialState
  let rows ← runCoreMemRows d initial [[]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard outputs == .ok ["0111"]

end Examples.«system-verilog».sem2.constant_function_selects_e
