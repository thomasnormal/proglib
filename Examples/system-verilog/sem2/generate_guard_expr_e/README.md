# Constant-generate guard receipt

This source-shaped fixture exercises a generate-if guard formed from a module
parameter under IEEE 1800-2023 §§27.1 and 27.2. Canonical E retains the guard:
at `WIDTH = 2` it selects the assignment `y = a`, while at `WIDTH = 1` it
selects the `y = 0` branch.

The receipt checks both elaborated branches over `0`, `1`, `x`, and `z` input
rows. Icarus Verilog 13.0 and Xcelium 24.03-s004 match canonical E exactly.
