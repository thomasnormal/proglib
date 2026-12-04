# Constant reduction expression

This clean-room fixture exercises a fixed-width reduction in a localparam
constant expression. IEEE 1800-2023 §§11.4.7 and 6.20 make `&VALUE` a
self-determined one-bit result whose operand keeps its declared four-bit
width. The ordinary route evaluates `FLAG` as `1` and drives `y` high.
