# Generate-chain constant-function refusal

This source-shaped fixture exercises a legal generate-if whose constant
function reads a package localparam chained through another package parameter.
Icarus Verilog and Xcelium both elaborate the design and produce the same
values. The canonical E memory route refuses the construct exactly while
binding the package-scoped `SHIFT`; it does not approximate the guard or
substitute a simulator result.

The construct is covered by IEEE 1800-2023 §§27.1, 27.2, and 27.5. No
canonical execution row is claimed after the refusal.
