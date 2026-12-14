import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.large_function_run_wall

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 largeFunctionRunWall from
  "Examples/system-verilog/sem2/large_function_run_wall/large_function_run_wall.sv.json"

def rows : Res (List String) := do
  let d ← largeFunctionRunWall.e
  let st ← d.initialState
  let sts ← runCoreMemRows d st [
    [("i_x", LVec.lit "00000000000000000000000000000000")],
    [("i_x", LVec.lit "00000000000000000000000000000001")],
    [("i_x", LVec.lit "11111111111111111111111110001000")],
    [("i_x", LVec.lit "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx")],
    [("i_x", LVec.lit "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz")]]
  .ok (sts.map fun st => SvState.showSignal (CoreMemState.view d st) "o_y")

#guard rows == .ok [
    "00000000000000000000000001111000",
    "00000000000000000000000001111001",
    "00000000000000000000000000000000",
    "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
    "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"]

end Examples.«system-verilog».sem2.large_function_run_wall
