# Memory operand width-cast refusal

This neutral wall covers an explicit size cast of an unpacked-memory operand
under IEEE 1800-2023 §§6.24.1 and 11.6.1. Canonical E preserves the
source-shaped memory read but refuses the unsupported `ConversionExpression:width`
execution boundary; Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on eight
time-zero rows, including known and x/z indices.
