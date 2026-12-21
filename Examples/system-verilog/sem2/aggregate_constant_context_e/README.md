# Package aggregate in a constant-function context

This source-shaped fixture exercises a package packed-vector parameter read from
an automatic constant function used by a module `localparam`, under IEEE
1800-2023 §§6.20 and 13.4. Slang resolves the package element and the function
call to `VALUE = 4'b1111` in the envelope. Canonical E retains the package
aggregate and function AST, then refuses the `localparam` differential with the
exact status that a package aggregate is unsupported in a constant context. It
does not substitute a different evaluator.

Icarus Verilog 13.0 accepts the unchanged source and produces `y = 4'b1111`.
Xcelium Verilog 24.03-s004 was given a bounded elaboration probe, reached top
level discovery, and timed out. No Xcelium oracle result is claimed.
