import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.function_loop_runtime_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 functionLoopRuntime
  from "Examples/system-verilog/sem2/function_loop_runtime_e/function_loop_runtime_e.sv.json"

def rows : Res (List String) := do
  let d ← PDesign.instantiateCoreMem functionLoopRuntime.pdesign []
  let states ← runCoreMemRows d d.initial
    [[("a", LVec.ofNat 4 0)], [("a", LVec.ofNat 4 1)],
     [("a", LVec.ofNat 4 5)], [("a", LVec.ofNat 4 15)],
     [("a", LVec.xVec 4)], [("a", LVec.lit "x1z0")]]
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard rows == .ok ["00000000", "00000001", "00000010", "00000100", "xxxxxxxx", "xxxxxxxx"]

end Examples.«system-verilog».sem2.function_loop_runtime_e
