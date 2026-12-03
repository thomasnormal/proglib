import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.function_case_runtime_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 functionCaseRuntime
  from "Examples/system-verilog/sem2/function_case_runtime_e/function_case_runtime_e.sv.json"

def rows : Res (List String) := do
  let d ← PDesign.instantiateCoreMem functionCaseRuntime.pdesign []
  let states ← runCoreMemRows d d.initial
    [[("a", LVec.ofNat 4 0)], [("a", LVec.ofNat 4 1)],
     [("a", LVec.ofNat 4 15)], [("a", LVec.ofNat 4 7)],
     [("a", LVec.xVec 4)], [("a", LVec.lit "zzzz")]]
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard rows == .ok ["1010", "0101", "0011", "1100", "1100", "1100"]

end Examples.«system-verilog».sem2.function_case_runtime_e
