# Retained scalar event controls

The SystemVerilog frontend retains a plain event-controlled `always` as an
`AlwaysEvent` node.  Its finite scalar list carries `any`, `posedge`, or
`negedge` for each member.  IEEE 1800-2023 §9.4.2 makes the event list part of
the process meaning, so ingestion rejects an empty list, malformed edge, or
expression event rather than dropping the control or recovering it from source
text.  The frozen scalar process route remains a loud refusal.  Canonical E's
source-shaped memory route executes the retained scalar event list in its
Active/NBA pass and rechecks event sources after NBA commit.

The clean-room fixture
`Examples/system-verilog/event_control_repro/event_control_repro.sv` contains
`always @(posedge clk) q_clk <= a` and `always @(a or b) q_event = a ^ b`.
The parser envelope retains `posedge clk`, `a:any`, and `b:any`.  The
`event_control_repro_ecanon` row in `harness/sv/cases2.json` runs seven input
rows through canonical E and Icarus Verilog 13.0.  Every `a`, `b`, `q_clk`, and
`q_event` value matches.  A direct Xcelium 24.03-s004 run on the same fixture
and stimulus produced the same seven rows.  The harness's Xcelium invocation
was license-unavailable during this run, so the pinned Xcelium comparison is
recorded from that direct run and is not claimed as a harness-gated receipt.

## Harness event protocol

The generated testbench and both phase-2 runners use the same environment
protocol.  Inputs that occur in an elaborated edge event control are obtained
from the retained envelope AST, in event/declaration order.  Clock and reset
inputs start at `x`, with no declaration initializer.  Before row zero, the
preamble drives each edge input to its inactive level in a separate time slot.
This is a real event under IEEE 1800-2023 §9.4.2, including `x -> 0` as a
negedge and `x -> 1` as a posedge.

Each row then has three actions.  Data inputs change and settle.  Other edge
inputs, including asynchronous resets, change in their own time slots in the
retained order.  The selected clock changes to its active level, settles its
edge processes and NBA updates, and the harness samples.  Finally, the clock
returns to its inactive level in its own time slot before the next row's data
change.  The generated testbench therefore follows `change, delay, change,
delay, sample` with an explicit return-edge delay, and the canonical runners
execute the same steps with `CoreMemDesign.step`/`memStep`.
