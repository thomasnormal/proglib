# Constant-function select receipt

This source-shaped fixture exercises a constant function with a dynamic
indexed part-select, a package packed-vector index, and a parameter-sized
explicit cast under IEEE 1800-2023 §§6.24 and 13.4. Canonical E admits the
dynamic indexed part-select and the package aggregate member read. Icarus
Verilog 13.0 is exercised at `DEPTH = 1, 2, 3, 4, 8` and produces
`y = 4'b0111` at every point. Xcelium 24.03-s004 is run at the same points
when its license is available. If it cannot be started, the receipt records
that no Xcelium oracle result is claimed.

The function bodies, package select, and parameterized width remain parser
nodes in the generated envelope. Both selects remain source-shaped and no
simulator result is substituted for the loader's elaborated value.
