# W8 Active-before-NBA region-order battery

This source-shaped battery retains the nine h01-h09 schedule-audit designs and
f26's direct derived-clock divider. The source rows use `d = 1`, `0`, `x` and
`z` on each simulator. Icarus Verilog 13.0 and Xcelium 24.03-s004 are the
oracles. Canonical E refuses the three rows that reach the cycle executor with
`Event:edge-blocking-race`. The other six retain their existing named time-zero
refusals.

The expected old-value behavior is required by IEEE 1800-2023 §§4.4, 4.5,
10.4.1 and 10.4.2. The region-order executor is implemented in
`LeanModels/Sv/Kernel/CoreMemExec.lean`.
