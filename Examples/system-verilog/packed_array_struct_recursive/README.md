# Packed array of packed structs regression

This legacy self-check fixture keeps a packed array of packed structs with
constant element/member writes and reads. The approved envelope retains
`SelectTarget` and contains no `ArraySel`. The self-check returns `PASS`, and
Icarus Verilog 13.0 plus Xcelium 24.03-s004 both print `PASS`.
