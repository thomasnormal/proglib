# Automatic-function evaluator run wall

This neutral wall covers a source-shaped automatic function with sixteen typed
local temporaries and a continuous assignment under IEEE 1800-2023 §§10.4,
10.8, and 13.4. Canonical E retains the function body and returns the exact
32-bit results; Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on five rows,
including wraparound and x/z operands.
