/- A second continuous driver on a net element is a resolution case. This
   fixture accepts either the resolved result or a named refusal, never a silent
   last-driver value. IEEE 1800-2023 §§6.5 and 10.3.2. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.view_array_multi_driver_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 view_array_multi_driver_e from
  "Examples/system-verilog/sem2/view_array_multi_driver_e/view_array_multi_driver_e.sv.json"
def oneCycle : Res String := do
  let d ← PDesign.instantiateE2 view_array_multi_driver_e.pdesign [] (PDesign.surfaceFuel [])
  let s ← d.initialState
  let s ← d.step s [("clk", LVec.lit "0"), ("a", LVec.lit "0000")]
  let s ← d.step s [("clk", LVec.lit "1")]
  let s ← d.step s [("clk", LVec.lit "0")]
  pure (SvState.showSignal (CoreMemState.view d s) "y")
#guard match oneCycle with
  | .unsupported e => e.contains "NetSymbol:type" || e.contains "net array"
  | .ok row => row == "00xx"
  | .timeout => false
end Examples.«system-verilog».sem2.view_array_multi_driver_e.agree
