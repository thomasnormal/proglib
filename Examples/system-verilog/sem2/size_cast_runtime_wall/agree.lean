import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.size_cast_runtime_wall
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 sizeCastRuntimeWall
  from "Examples/system-verilog/sem2/size_cast_runtime_wall/size_cast_runtime_wall.sv.json"

#guard sizeCastRuntimeWall.pdesign.crossCheck == []

/-- The runtime fixed-localparam cast is evaluated by canonical E as a
source-shaped expression, with four-state results matching the simulators. -/
def output (row : List (String × LVec)) : Option String :=
  match sizeCastRuntimeWall.e with
  | .ok d =>
      match runCoreMemRows d d.initial [row] with
      | .ok [st] => (SvState.lookup (CoreMemState.view d st) "o_sum").map LVec.toBinString
      | _ => none
  | _ => none

#guard output [("i_base", LVec.ofNat 16 1), ("i_off", LVec.ofNat 4 2)] ==
  some "0000000000000011"
#guard output [("i_base", LVec.ofNat 16 65535), ("i_off", LVec.ofNat 4 1)] ==
  some "0000000000000000"
#guard output [("i_base", LVec.ofNat 16 0x1234), ("i_off", LVec.ofNat 4 15)] ==
  some "0001001001000011"
#guard output [("i_base", LVec.xVec 16), ("i_off", LVec.ofNat 4 2)] ==
  some "xxxxxxxxxxxxxxxx"
#guard output [("i_base", LVec.ofNat 16 1), ("i_off", LVec.xVec 4)] ==
  some "xxxxxxxxxxxxxxxx"
#guard output [("i_base", LVec.lit "zzzzzzzzzzzzzzzz"), ("i_off", LVec.lit "zzzz")] ==
  some "xxxxxxxxxxxxxxxx"

end Examples.«system-verilog».sem2.size_cast_runtime_wall
