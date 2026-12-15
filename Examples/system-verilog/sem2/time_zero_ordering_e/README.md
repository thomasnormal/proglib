# Time-zero ordering status

This source-shaped fixture combines mandatory `always_comb` activation with an
edge-sensitive consumer under IEEE 1800-2023 §§4.7 and 9.2.2.2.2. The old
`Event:time-zero` load refusal is retired: canonical E loads the design and
retains explicit `Schedule:cross-step` and `Schedule:edge-level` obligations
for `comb_value`, without claiming schedule independence. Icarus Verilog 13.0
and Xcelium 24.03-s004 provide the aligned four-row source oracle.

Run the receipt with
`python3 Examples/system-verilog/sem2/time_zero_ordering_e/check.py`.
