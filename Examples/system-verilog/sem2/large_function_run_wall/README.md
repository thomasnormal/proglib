# Automatic-function evaluator run wall

This neutral wall covers a source-shaped automatic function with sixteen typed
local temporaries and a continuous assignment under IEEE 1800-2023 §§10.4,
10.8, and 13.4. Canonical E retains the function body and returns the exact
32-bit results. Icarus Verilog 13.0 matches all five pinned rows, including
wraparound and x/z operands. The bounded Xcelium probe is attempted separately.
When it times out, this receipt records no Xcelium oracle result.

The checker bounds the Xcelium probe to 30 seconds in its own process group.
When that bound expires, it cleans up the process and reports that no Xcelium
oracle result is claimed for the run.
