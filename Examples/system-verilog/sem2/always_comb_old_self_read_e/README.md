# `always_comb` read-before-write refusal

This source-shaped fixture reads `t` before the same activation writes `t`.
IEEE 1800-2023 §9.2.2.2.1 excludes a variable written in an `always_comb`
block from that block's implicit sensitivity list, so the first read observes
the current store value established by startup or a prior activation. Canonical
E refuses this shape because its combinational and cycle views do not yet have a
theorem relating that current-store behavior to a settled result. The refusal
is deliberate and remains separate from the complete-write case.

Icarus Verilog 13.0 rows record the simulator behavior. No Xcelium oracle result
is claimed.
