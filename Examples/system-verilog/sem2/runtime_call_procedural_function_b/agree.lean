import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.runtime_call_procedural_function_b.agree

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 rcpf_b from "Examples/system-verilog/sem2/runtime_call_procedural_function_b/runtime_call_procedural_function_b.sv.json"

def outputs : Res (List String) := do
  let d ← PDesign.instantiateE2 rcpf_b.pdesign [] (PDesign.surfaceFuel [])
  let rows ← runCoreMemRows d d.initial [
    [("d", LVec.ofString? "0000" |>.getD (LVec.xVec 4))],
    [("d", LVec.ofString? "0001" |>.getD (LVec.xVec 4))],
    [("d", LVec.ofString? "0101" |>.getD (LVec.xVec 4))],
    [("d", LVec.ofString? "1111" |>.getD (LVec.xVec 4))],
    [("d", LVec.ofString? "x1z0" |>.getD (LVec.xVec 4))]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard outputs == .ok ["00000000", "00000001", "00000010", "00000100", "xxxxxxxx"]

end Examples.«system-verilog».sem2.runtime_call_procedural_function_b.agree
