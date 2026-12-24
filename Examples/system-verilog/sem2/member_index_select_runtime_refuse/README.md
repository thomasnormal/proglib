# Packed-struct computed member select

This neutral fixture exercises a computed `genvar` bit select through a packed
struct member, under IEEE 1800-2023 §§7.2.1 and 11.5.1. The approved Slang
envelope retains the member-index expression as a `BitSel` with a parser-shaped
arithmetic index, and canonical E accepts the generated member reads.

Icarus Verilog 13.0 and Xcelium 24.03-s004 accept the source and agree on six
known/X/Z rows.
