import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.packed_chain_constant_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 packedChain
  from "Examples/system-verilog/sem2/packed_chain_constant_e/packed_chain_constant_e.sv.json"
def output : Res String := do
  let d ← packedChain.e
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")
#guard output == .ok "0"
end Examples.«system-verilog».sem2.packed_chain_constant_e
