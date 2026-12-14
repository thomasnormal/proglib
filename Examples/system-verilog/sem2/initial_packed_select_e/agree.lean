import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.initial_packed_select_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 initialPackedSelectE from
  "Examples/system-verilog/sem2/initial_packed_select_e/initial_packed_select_e.sv.json"

#guard initialPackedSelectE.pdesign.crossCheck == []

def output : Res (String × String) := do
  let d ← initialPackedSelectE.e
  let s ← d.initialState
  pure (SvState.showSignal (CoreMemState.view d s) "index_y",
    SvState.showSignal (CoreMemState.view d s) "range_y")

#guard output == .ok ("x", "01")

end Examples.«system-verilog».sem2.initial_packed_select_e
