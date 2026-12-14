# Parameter-dependent sized constant canonical-E admission

This source exercises IEEE 1800-2023 §§6.24.1, 11.8.2, and 20.8.1. A
parameter-dependent sized cast supplies a localparam packed value used by a
constant conditional. Canonical E retains the cast width expression and
evaluates the three parameter points `D=1`, `D=2`, and `D=4`.

The canonical rows are `q1=0 q2=10 q4=1010`; Icarus Verilog 13.0 and Xcelium
24.03-s004 accept the source and agree with that row.
