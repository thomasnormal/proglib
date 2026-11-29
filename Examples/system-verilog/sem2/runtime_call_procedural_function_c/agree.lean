import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.runtime_call_procedural_function_c.agree

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 rcpf_c from "Examples/system-verilog/sem2/runtime_call_procedural_function_c/runtime_call_procedural_function_c.sv.json"

def outputs : Res (List String) := do
  let d ← PDesign.instantiateE2 rcpf_c.pdesign [] (PDesign.surfaceFuel [])
  let rows ← runCoreMemRows d d.initial [
    [("d", LVec.ofString? "00000000" |>.getD (LVec.xVec 8))],
    [("d", LVec.ofString? "00000001" |>.getD (LVec.xVec 8))],
    [("d", LVec.ofString? "01010101" |>.getD (LVec.xVec 8))],
    [("d", LVec.ofString? "11111111" |>.getD (LVec.xVec 8))],
    [("d", LVec.ofString? "x1z00000" |>.getD (LVec.xVec 8))]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard outputs == .ok ["00000001", "00000010", "01010110", "00000000", "xxxxxxxx"]

end Examples.«system-verilog».sem2.runtime_call_procedural_function_c.agree
