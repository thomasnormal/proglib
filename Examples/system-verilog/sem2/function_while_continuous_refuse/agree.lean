import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.function_while_continuous_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 functionWhileContinuousRefuse
  from "Examples/system-verilog/sem2/function_while_continuous_refuse/function_while_continuous_refuse.sv.json"

def rows : Res (List String) := do
  let d ← PDesign.instantiateCoreMem functionWhileContinuousRefuse.pdesign []
  let st ← d.initialState
  let states ← runCoreMemRows d st
    [[("a", LVec.ofNat 8 0), ("b", LVec.ofNat 8 5)],
     [("a", LVec.ofNat 8 19), ("b", LVec.ofNat 8 5)],
     [("a", LVec.ofNat 8 20), ("b", LVec.ofNat 8 5)],
     [("a", LVec.ofNat 8 19), ("b", LVec.ofNat 8 0)],
     [("a", LVec.ofNat 8 255), ("b", LVec.ofNat 8 16)],
     [("a", LVec.lit "x0000001"), ("b", LVec.ofNat 8 5)],
     [("a", LVec.ofNat 8 19), ("b", LVec.lit "z0000101")],
     [("a", LVec.xVec 8), ("b", LVec.lit "z0000101")]]
  .ok (states.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

#guard match rows with
  | .unsupported msg => msg.contains "Statement:WhileLoopStatement"
  | _ => false

end Examples.«system-verilog».sem2.function_while_continuous_refuse
