# Explicit conversion in an initial-state expression

This clean-room source exercises IEEE 1800-2023 §§10.4 and 6.24.1: an
`initial` assignment writes an output from an explicit sized conversion.  The
conversion is evaluated in the initial-state path at its declared eight-bit
context; no source rewrite or runtime approximation is used.

The Lean receipt checks the defaults differential and initial state.  The
simulator receipt has one matching row on Icarus Verilog 13.0 and Xcelium
24.03-s004.
