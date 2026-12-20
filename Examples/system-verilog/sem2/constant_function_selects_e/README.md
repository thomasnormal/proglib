# Constant-function select receipt

This source-shaped fixture exercises a constant function with a dynamic
indexed part-select, a package packed-vector index, and a parameter-sized
explicit cast under IEEE 1800-2023 §§6.24 and 13.4. Canonical E admits the
dynamic indexed part-select in the constant function and then refuses the
package aggregate member read in the next constant function with the exact
structured status `package aggregate 'constant_select_types::IMPLEMENTED' in a
constant context`. Icarus Verilog 13.0 is
exercised at `DEPTH = 1, 2, 3, 4, 8` and produces `y = 4'b0111` at every
point. Xcelium 24.03-s004 is run at the same points when its license is
available. If it cannot be started, the receipt records that no Xcelium
oracle result is claimed.

The function bodies, package select, and parameterized width remain parser
nodes in the generated envelope. The admitted indexed select remains
source-shaped and no simulator result is substituted for the remaining
canonical refusal.
