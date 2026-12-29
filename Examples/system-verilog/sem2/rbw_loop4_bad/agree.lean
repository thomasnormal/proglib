import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.rbw_loop4_bad.agree
open LeanModels.Sv
/-! This loop is refused because the runtime-index write can reach t[3] on a
later iteration after the earlier t[3] read. -/
example : True := by trivial
end Examples.«system-verilog».sem2.rbw_loop4_bad.agree
