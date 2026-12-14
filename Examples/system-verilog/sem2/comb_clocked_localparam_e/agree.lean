import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.comb_clocked_localparam_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 combClockedLocalparam from
  "Examples/system-verilog/sem2/comb_clocked_localparam_e/comb_clocked_localparam_e.sv.json"

def rows : Res (List String) := do
  let d ← PDesign.instantiateE2 combClockedLocalparam.pdesign [4]
    (PDesign.surfaceFuel [4])
  let rs ← runCoreMemRows d d.initial [
    [("clk", LVec.ofNat 1 0), ("a", LVec.ofNat 4 0)],
    [("clk", LVec.ofNat 1 0), ("a", LVec.ofNat 4 5)],
    [("clk", LVec.ofNat 1 1), ("a", LVec.ofNat 4 5)],
    [("clk", LVec.ofNat 1 0), ("a", LVec.ofNat 4 10)],
    [("clk", LVec.ofNat 1 1), ("a", LVec.ofNat 4 10)],
    [("clk", LVec.xVec 1), ("a", LVec.xVec 4)],
    [("clk", LVec.ofLogic .l0), ("a", LVec.xVec 4)],
    [("clk", LVec.ofLogic .l1), ("a", LVec.xVec 4)] ]
  .ok (rs.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard rows == .ok ["xxxx", "xxxx", "0101", "0101", "1010", "1010", "1010", "xxxx"]

end Examples.«system-verilog».sem2.comb_clocked_localparam_e
