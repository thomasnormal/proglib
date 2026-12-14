# Packed-memory slice refusal

This neutral wall covers a parameterized packed slice selected from an
unpacked memory element under IEEE 1800-2023 §§7.4.6 and 11.5.1. Canonical E
retains the source-shaped memory and part-select nodes but refuses the
unsupported `PartSel:base` execution boundary; Icarus Verilog 13.0 and
Xcelium 24.03-s004 agree on five known and x/z data rows.
