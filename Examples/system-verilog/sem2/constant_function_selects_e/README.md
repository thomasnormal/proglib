# Constant-function select receipt

This source-shaped fixture exercises a constant function with a dynamic
indexed part-select, a package packed-vector index, and a parameter-sized
explicit cast under IEEE 1800-2023 §§6.24 and 13.4. Canonical E refuses the
dynamic indexed part-select in a constant context with the exact structured
status `RangeSelectExpression:dynamic-indexed`. Icarus Verilog 13.0 is
exercised at `DEPTH = 1, 2, 3, 4, 8` and produces `y = 4'b0111` at every
point. Xcelium 24.03-s004 is run at the same points when its license is
available. If it cannot be started, the receipt records that no Xcelium
oracle result is claimed.

The function bodies, package select, and parameterized width remain parser
nodes in the generated envelope; no source lowering is introduced and no
simulator result is substituted for the canonical refusal.
