# Local declaration in `always_comb`

This neutral wall keeps a block-local temporary as a parser-shaped declaration
inside `always_comb`, under IEEE 1800-2023 §§9.2.2.2.1 and 10.4. Canonical E
retains the hoisted local declaration and executes the copy without inventing a
separate lowering. Icarus Verilog 13.0 and Xcelium 24.03-s004 provide the
differential rows for known and four-state inputs.

Run the receipt with
`python3 Examples/system-verilog/sem2/local_decl_always_comb_e/check.py`.
