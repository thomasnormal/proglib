# Canonical-E memory beside `always_comb`

This clean-room source retains a one-rank unpacked memory, an edge NBA write,
and an `always_comb` body that reads a memory cell and a scalar input. Its
time-zero activation overlaps the input `clk` edge in the row driver, so
canonical E gives the exact `Event:time-zero` refusal required by IEEE
1800-2023 §§4.7 and 9.2.2.2.2. Icarus Verilog 13.0 and readiness-gated
Xcelium 24.03-s004 still provide the four source rows.

The Lean receipt checks the refusal and the checker compares the simulator rows
without selecting one startup order.
