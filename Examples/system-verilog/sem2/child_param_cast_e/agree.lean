import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem

namespace Examples.«system-verilog».sem2.child_param_cast_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

set_option maxRecDepth 100000 in
load_design_sv2 childParamCast
  from "Examples/system-verilog/sem2/child_param_cast_e/child_param_cast_e.sv.json"

#guard childParamCast.pdesign.crossCheckFull == ([], 2)

def outputs : Res (List String) := do
  let d ← childParamCast.e
  let rows ← runCoreMemRows d d.initial
    [[("i_d", LVec.ofNat 8 0)], [("i_d", LVec.ofNat 8 1)],
     [("i_d", LVec.ofNat 8 255)], [("i_d", LVec.xVec 8)],
     [("i_d", LVec.lit "zzzzzzzz")]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "o_q")

#guard outputs == .ok ["00000111", "00000110", "11111000", "xxxxxxxx", "xxxxxxxx"]

end Examples.«system-verilog».sem2.child_param_cast_e
