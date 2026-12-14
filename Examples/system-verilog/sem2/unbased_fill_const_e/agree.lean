import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.unbased_fill_const_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 unbasedFillConst
  from "Examples/system-verilog/sem2/unbased_fill_const_e/unbased_fill_const_e.sv.json"

def outputs (lim : Int) : Res (List String) := do
  let d ← PDesign.instantiateCoreMem unbasedFillConst.pdesign [lim]
  let s ← d.initialState
  let rows ← runCoreMemRows d s [
    [("i_a", LVec.ofNat 2 0)], [("i_a", LVec.ofNat 2 1)],
    [("i_a", LVec.ofNat 2 2)], [("i_a", LVec.ofNat 2 3)]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "o_y")

#guard outputs 2 == .ok ["00", "01", "10", "11"]
#guard outputs 0 == .ok ["01", "00", "11", "10"]

end Examples.«system-verilog».sem2.unbased_fill_const_e
