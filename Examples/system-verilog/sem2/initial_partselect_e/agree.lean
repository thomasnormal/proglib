import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.initial_partselect_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 initialPartselectE from
  "Examples/system-verilog/sem2/initial_partselect_e/initial_partselect_e.sv.json"

#guard initialPartselectE.pdesign.crossCheck == []

def output : Res String := do
  let d ← initialPartselectE.e
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

-- The input starts at x at time zero, so the four-bit initial part-select is x.
#guard output == .ok "xxxx"
end Examples.«system-verilog».sem2.initial_partselect_e
