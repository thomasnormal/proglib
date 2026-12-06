# Packed part-select in an initial-state expression

This clean-room source exercises IEEE 1800-2023 §§10.4 and 11.5.1: an
`initial` assignment reads the low four bits of an eight-bit input.  At time
zero the input is still `x`, so the source-shaped part-select yields four
`x` bits; no unsupported placeholder or scalar-width approximation is used.

The Lean receipt checks the defaults differential and `initialState`.  The
simulator receipt has one matching time-zero row on Icarus Verilog 13.0 and
Xcelium 24.03-s004.
