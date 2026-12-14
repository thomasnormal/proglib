import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.packed_chain_initial_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 packedChainInitial from
  "Examples/system-verilog/sem2/packed_chain_initial_e/packed_chain_initial_e.sv.json"

def outputAt : Res String := do
  let d ← packedChainInitial.e
  let st ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d st) "bit_out")

#guard outputAt == .ok "x"

end Examples.«system-verilog».sem2.packed_chain_initial_e
