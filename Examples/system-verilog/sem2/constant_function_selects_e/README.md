# Constant-function select receipt

This source-shaped fixture exercises a constant function with a dynamic
indexed part-select, a package packed-vector index, and a parameter-sized
explicit cast under IEEE 1800-2023 §§6.24 and 13.4. Canonical E refuses the
dynamic indexed part-select only outside this narrow constant-function tier;
here it retains the source-shaped bounds and evaluates the function as written.
Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 all load and produce
`y = 4'b0111`.

The function bodies, package select, and parameterized width remain parser
nodes in the generated envelope; no source lowering is introduced and no
simulator result is substituted for E.
