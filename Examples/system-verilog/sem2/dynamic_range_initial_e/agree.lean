import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.dynamic_range_initial_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 dynamicRangeInitial from
  "Examples/system-verilog/sem2/dynamic_range_initial_e/dynamic_range_initial_e.sv.json"

def outputAt : Res String := do
  let d ← dynamicRangeInitial.e
  let st ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d st) "y")

#guard outputAt == .ok "xxxx"

end Examples.«system-verilog».sem2.dynamic_range_initial_e
