import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.initial_conversion_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 initialConversionE from
  "Examples/system-verilog/sem2/initial_conversion_e/initial_conversion_e.sv.json"

#guard initialConversionE.pdesign.crossCheck == []

def output : Res String := do
  let d ← initialConversionE.e
  let s ← d.initialState
  .ok (SvState.showSignal (CoreMemState.view d s) "y")

#guard output == .ok "00000111"
end Examples.«system-verilog».sem2.initial_conversion_e
