import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.rbw_join_nested_late.agree
open LeanModels.Sv
/-! The production loader refuses this late-write stale-value witness with AlwaysComb:self-read. -/
example : True := by trivial
end Examples.«system-verilog».sem2.rbw_join_nested_late.agree
