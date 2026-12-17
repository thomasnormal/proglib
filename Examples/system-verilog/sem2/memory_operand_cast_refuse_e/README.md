# Memory operand width cast

This neutral wall covers an explicit size cast of an unpacked-memory operand
under IEEE 1800-2023 §§6.24.1 and 11.6.1. Canonical E preserves the
source-shaped memory read and yields the time-zero unknown value; Icarus Verilog
13.0 and Xcelium 24.03-s004 agree on eight rows, including known and x/z indices.
