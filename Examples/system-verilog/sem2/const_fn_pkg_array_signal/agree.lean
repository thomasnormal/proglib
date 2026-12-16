import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.const_fn_pkg_array_signal

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 constFnPkgArraySignal
  from "Examples/system-verilog/sem2/const_fn_pkg_array_signal/const_fn_pkg_array_signal.sv.json"

#guard constFnPkgArraySignal.pdesign.crossCheckFull == ([], 4)

def outputs : Res (List String) := do
  let d ← constFnPkgArraySignal.e
  let rows ← runCoreMemRows d d.initial
    [[("i_a", LVec.ofNat 4 0)], [ ("i_a", LVec.ofNat 4 10)],
     [("i_a", LVec.ofNat 4 15)], [("i_a", LVec.xVec 4)],
     [("i_a", LVec.lit "zzzz")]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "o_y")

#guard outputs == .ok ["0000", "1010", "1111", "xxxx", "zzzz"]

end Examples.«system-verilog».sem2.const_fn_pkg_array_signal
