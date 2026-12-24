# Package aggregate in a constant-function context

This source-shaped fixture exercises a package packed-vector constant read from
an automatic constant function used by a module `localparam`, under IEEE
1800-2023 §§11.2.1, 13.4.3, and 26.3. Slang resolves the package element and
the function call to `VALUE = 4'b1111` in the envelope. Canonical E retains the
package aggregate and function AST and evaluates the read through the shared
aggregate value relation.

Icarus Verilog 13.0 accepts the unchanged source and produces `y = 4'b1111`.
The bounded Xcelium Verilog 24.03-s004 probe timed out, so no Xcelium oracle
result is claimed. The fixture check records the Icarus row and verifies
byte-identical envelope regeneration.
