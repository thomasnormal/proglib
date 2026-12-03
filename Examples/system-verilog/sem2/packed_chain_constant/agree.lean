import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.packed_chain_constant
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 packedChain
  from "Examples/system-verilog/sem2/packed_chain_constant/packed_chain_constant.sv.json"

def outputAt : Res String := do
  let d ← PDesign.instantiateCoreMem packedChain.pdesign []
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

#guard outputAt == .ok "0"

end Examples.«system-verilog».sem2.packed_chain_constant
