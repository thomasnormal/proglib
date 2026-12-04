import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.constant_reduction
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 constantReduction
  from "Examples/system-verilog/sem2/constant_reduction/constant_reduction.sv.json"

def outputAt : Res String := do
  let d ← PDesign.instantiateCoreMem constantReduction.pdesign []
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

#guard outputAt == .ok "1"

end Examples.«system-verilog».sem2.constant_reduction
