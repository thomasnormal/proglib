# Signed package aggregate bit select in a constant expression

This neutral regression covers a bit select from a signed packed package
constant in an arithmetic constant expression. IEEE 1800-2023 §11.8.1 makes
the selected bit one-bit unsigned, and §11.6.1 sizes the addition to four bits.
The source therefore evaluates `y` to `4'b0001`.

Icarus Verilog 13.0 produces one matching row. The bounded Xcelium probe was
unavailable or timed out, so no Xcelium oracle result is claimed.
