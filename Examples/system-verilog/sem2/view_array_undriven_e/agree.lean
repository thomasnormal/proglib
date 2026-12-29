/- An undriven element of an unpacked net array reads z while its driven sibling
   follows the source. IEEE 1800-2023 §§6.5, 6.6 and 10.3.2. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.view_array_undriven_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 view_array_undriven_e from
  "Examples/system-verilog/sem2/view_array_undriven_e/view_array_undriven_e.sv.json"
def outputs : Res String := do
  let d ← PDesign.instantiateE2 view_array_undriven_e.pdesign [] (PDesign.surfaceFuel [])
  let s ← d.initialState
  let s ← d.step s [("clk", LVec.lit "0"), ("a", LVec.lit "1010")]
  let s ← d.step s [("clk", LVec.lit "1")]
  let s ← d.step s [("clk", LVec.lit "0")]
  pure (String.intercalate " " [
    SvState.showSignal (CoreMemState.view d s) "y0",
    SvState.showSignal (CoreMemState.view d s) "y1"])
#guard match outputs with
  | .ok row => row == "1010 zzzz"
  | .timeout | .unsupported _ => false
#eval outputs
end Examples.«system-verilog».sem2.view_array_undriven_e.agree
