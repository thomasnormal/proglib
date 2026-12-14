import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.function_local_target_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 functionLocalTarget from
  "Examples/system-verilog/sem2/function_local_target_e/function_local_target_e.sv.json"

def output : Res String := do
  let d ← functionLocalTarget.e
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

#guard output == .ok "1"

end Examples.«system-verilog».sem2.function_local_target_e
