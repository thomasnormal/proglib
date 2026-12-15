# Nested unpacked-memory rank refusal

This neutral wall covers a parameterized two-rank unpacked memory under IEEE
1800-2023 §§7.4.1 and 7.4.6. Canonical E preserves the source-shaped nested
memory declaration but refuses the unsupported `UnpackedDecl:rank` execution
boundary; Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on seven time-zero
rows, including known and x/z input values.
