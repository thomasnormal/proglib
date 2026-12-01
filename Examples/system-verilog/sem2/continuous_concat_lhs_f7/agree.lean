/- Continuous concatenation targets, IEEE 1800-2023 §§10.3.2 and 11.4.12. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.continuous_concat_lhs_f7.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 concatLhsF7 from
  "Examples/system-verilog/sem2/continuous_concat_lhs_f7/concat_lhs_demo.sv.json"
#guard concatLhsF7.pdesign.crossCheckFull.1 == []
private def rows : Res (List (String × String × String)) := do
  let d ← PDesign.instantiateE2 concatLhsF7.pdesign [] 128
  let s ← d.initialState
  let states ← runCoreMemRows d s [
    [("i_word", .ofNat 12 0xabc)],
    [("i_word", .ofNat 12 0)],
    [("i_word", .lit "xzz101010101")]]
  pure (states.map fun st =>
    (SvState.showSignal (CoreMemState.view d st) "i_word",
     SvState.showSignal (CoreMemState.view d st) "o_hi",
     SvState.showSignal (CoreMemState.view d st) "o_lo"))
#guard rows == .ok [
  ("101010111100", "1010", "10111100"),
  ("000000000000", "0000", "00000000"),
  ("xzz101010101", "xzz1", "01010101")]
end Examples.«system-verilog».sem2.continuous_concat_lhs_f7.agree
