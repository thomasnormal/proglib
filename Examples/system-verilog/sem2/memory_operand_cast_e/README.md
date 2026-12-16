# Unpacked memory-element sized casts

This receipt covers IEEE 1800-2023 §6.24.1 sized casts whose operand is a
source-shaped one-rank unpacked memory element.  The memory declaration keeps
its packed element width and signedness; the runtime evaluator reads the
selected cell and applies signed or unsigned resize at the cast width.

Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 match six rows: four
known indices containing 0/1/x/z data, plus unknown-index reads.  Unknown
indices remain all-x, while signed widening sign-extends x/z-preserving cell
bits exactly as the simulators do.
