# Automatic function local unpacked array

The ordinary route retains the automatic function frame and its fixed local
array as parser-shaped `FnDecl` and `ArraySel` nodes. The evaluator initializes
and updates that frame for each call under IEEE 1800-2023 §§13.4 and 13.5.
Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on the known and x/z rows in
the clean-room source.
