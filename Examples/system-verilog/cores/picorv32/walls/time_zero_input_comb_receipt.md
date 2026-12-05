# Canonical-E time-zero startup wall

This clean-room fixture isolates the canonical-E refusal reached by the
RISCV_FORMAL PicoRV32 envelope.  `time_zero_input_comb` copies an input in an
`always_comb` process and samples that copy in `always_ff @(posedge clk)`.
`time_zero_comb_no_input` keeps its `always_comb` body independent of inputs.
The testbench starts `clk` low, changes `d` at 2 ns, and takes its first edge
at 5 ns, so the exercised environment has no clock edge at time zero.

IEEE 1800-2023 §9.2.2.2.2 mandates the `always_comb` time-zero activation, and
§4.7 leaves the order of concurrent events in a time slot open.  Canonical E
currently refuses both modules with

```
Event:time-zero: 4.7/9.2.2.2.2: input edge 'clk' can race the mandatory always_comb time-zero activation; canonical E refuses the unresolved startup ordering
```

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 both
report `ROW first=1 second=x`.  The checker records both envelope hashes and
runs the exact refusal probes for each top module.

This is a `REQUEST ls-sv:` for the general lane.  The refusal should be
narrowed to an environment that actually presents an input edge at time zero,
or represented as a scheduling proof obligation, so ordinary clocked modules
with an `always_comb` process can load without changing their RTL.

## Issue 13 (2026-12-02)

Canonical E now loads both modules: scheduling races are schedule detectors plus
a status that is never "established", not load-time refusals.  The refusal's
condition is kept as the coarse detector `Schedule:input-edge` (`clk`).  The two
probes pin that list, the retained pre-change loader's refusal (the message
above), and canonical E's value on this receipt's row (first = 1, second = x, as
both simulators report).
