# Canonical-E latch feeding an edge process

This source-shaped fixture combines `always_latch if (en) q = d` with `always_ff @(posedge clk) y <= q` under IEEE 1800-2023 §§9.2.2.3, 9.4.2 and 10.4.2. Canonical E admits both parser nodes and settles the latch before the edge process samples it.

The nine rows cover closed/open latch updates, held state, and x/z data. Icarus Verilog 13.0 and Xcelium 24.03-s004 both produce `x x`, `0 x`, `0 0`, `0 0`, `0 0`, `x 0`, `x x`, `x x`, `x x`, matching the canonical-E receipt.
