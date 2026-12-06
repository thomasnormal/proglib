# Explicit sized conversion in a constant function

This clean-room source exercises IEEE 1800-2023 §§6.20 and 6.24.1: a
module-level package constant is passed through an explicit 32-bit conversion
inside an automatic constant function, and the result selects a localparam
offset.  The conversion remains source-shaped and is evaluated before the
localparam is bound; no runtime function body is rewritten.

The Lean receipt checks the defaults differential, retained function, and four
four-state output rows.  The simulator receipt matches Icarus Verilog 13.0 and
Xcelium 24.03-s004.
