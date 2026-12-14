# Nested package `$bits` canonical-E admission

This source exercises IEEE 1800-2023 §§6.20.2, 7.2, and 20.6.2: a packed
struct-valued package constant is queried through one of its packed members in
a declared signal range. The member width is fixed at 8, so the declaration is
admitted and the canonical row is `q=10100101`.

Icarus Verilog 13.0 and Xcelium 24.03-s004 both accept the source and agree
with the canonical row.
