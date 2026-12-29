/- Unpacked net elements remain ordinary four-state nets through nested generate
   expansion and one level of hierarchy. Unknown and out-of-range selects yield
   x-valued elements. IEEE 1800-2023 §§6.5, 7.4.6, 9.4.2, 10.3.2 and 27.4. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.view_array_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 view_array_e from
  "Examples/system-verilog/sem2/view_array_e/view_array_e.sv.json"

def outputs : Res (List String) := do
  let d ← match PDesign.instantiateE2H view_array_e.pdesign view_array_e.plib [] with
    | .ok d => pure d
    | .timeout => .timeout
    | .unsupported e => .unsupported e
  let rows := [
    [("clk", LVec.lit "0"), ("d", LVec.lit "10110011"), ("i", LVec.lit "0")],
    [("clk", LVec.lit "1")],
    [("clk", LVec.lit "0")],
    [("clk", LVec.lit "1"), ("d", LVec.lit "01011010"), ("i", LVec.lit "1")],
    [("clk", LVec.lit "0")],
    [("clk", LVec.lit "1"), ("i", LVec.lit "x")],
    [("clk", LVec.lit "0")],
    [("clk", LVec.lit "1"), ("i", LVec.lit "10")],
    [("clk", LVec.lit "0")]]
  match runCoreMemRows d d.initial rows with
  | .ok states => pure (states.map (fun s => String.intercalate " " [
        SvState.showSignal (CoreMemState.view d s) "y",
        SvState.showSignal (CoreMemState.view d s) "child_y",
        SvState.showSignal (CoreMemState.view d s) "static0",
        SvState.showSignal (CoreMemState.view d s) "static1"]))
  | .timeout => .timeout
  | .unsupported e => .unsupported e
#guard match outputs with
  | .ok rows => rows == [
      "xxxx 0011 xxxx xxxx",
      "0011 0011 0011 1011",
      "0011 0011 0011 1011",
      "0101 0101 1010 0101",
      "0101 0101 1010 0101",
      "xxxx xxxx 1010 0101",
      "xxxx xxxx 1010 0101",
      "xxxx xxxx 1010 0101",
      "xxxx xxxx 1010 0101"]
  | .timeout | .unsupported _ => false
#eval outputs
end Examples.«system-verilog».sem2.view_array_e.agree
