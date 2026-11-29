import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.runtime_call_procedural_function_a.agree

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 rcpf_a from "Examples/system-verilog/sem2/runtime_call_procedural_function_a/runtime_call_procedural_function_a.sv.json"

def outputs : Res (List String) := do
  let d ← PDesign.instantiateE2 rcpf_a.pdesign [] (PDesign.surfaceFuel [])
  let rows ← runCoreMemRows d d.initial [
    [("clk", LVec.ofNat 1 0), ("d", LVec.ofString? "0000" |>.getD (LVec.xVec 4))],
    [("clk", LVec.ofNat 1 1), ("d", LVec.ofString? "0000" |>.getD (LVec.xVec 4))],
    [("clk", LVec.ofNat 1 0), ("d", LVec.ofString? "0001" |>.getD (LVec.xVec 4))],
    [("clk", LVec.ofNat 1 1), ("d", LVec.ofString? "0001" |>.getD (LVec.xVec 4))],
    [("clk", LVec.ofNat 1 0), ("d", LVec.ofString? "x1z0" |>.getD (LVec.xVec 4))],
    [("clk", LVec.ofNat 1 1), ("d", LVec.ofString? "x1z0" |>.getD (LVec.xVec 4))]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

#guard outputs == .ok ["xxxxxxxx", "00000000", "00000000", "00000001", "00000001", "xxxxxxxx"]

end Examples.«system-verilog».sem2.runtime_call_procedural_function_a.agree
