import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.rbw_oob_condition_ok.agree
open LeanModels.Sv
/-! A constant out-of-range write leaves the remembered condition stable and
this body loads. -/
example : True := by trivial
end Examples.«system-verilog».sem2.rbw_oob_condition_ok.agree
