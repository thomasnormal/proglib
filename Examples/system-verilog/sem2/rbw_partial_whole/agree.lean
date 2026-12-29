import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.rbw_partial_whole.agree
open LeanModels.Sv
/-! The partial write does not cover the whole read. -/
/--
error: load_design_sv2: 'Examples/system-verilog/sem2/rbw_partial_whole/rbw_partial_whole.sv.json' REFUSED — at the defaults, in the instantiated design of module 'rbw_partial_whole': always_comb block reads bits [3:1] of 't' before writing them on some path through its body, and writes them later on that path: IEEE 1800-2023 §9.2.2.2.1 leaves the variables a block writes out of its implicit sensitivity list, so an event-driven simulator runs the block once per wake-up and that read sees the PREVIOUS run's value (Icarus 12, Xcelium), while the settle semantics re-runs the block to its fixpoint (as Verilator 5.042 and Yosys 0.53 do): no answer is safe, so the block is refused (write the bits before every read of them, or move the read after the last write) (`AlwaysComb:self-read`, `Stmt2.combAdmits`)
-/
#guard_msgs (whitespace := lax) in
load_design_sv2 design from "Examples/system-verilog/sem2/rbw_partial_whole/rbw_partial_whole.sv.json"
end Examples.«system-verilog».sem2.rbw_partial_whole.agree
