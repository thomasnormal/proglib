import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.unbased_literal_constant

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 unbasedLiteral
  from "Examples/system-verilog/sem2/unbased_literal_constant/unbased_literal_constant.sv.json"

def outputAt : Res String := do
  let d ← PDesign.instantiateCoreMem unbasedLiteral.pdesign []
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

#guard outputAt == .ok "0000"

end Examples.«system-verilog».sem2.unbased_literal_constant
