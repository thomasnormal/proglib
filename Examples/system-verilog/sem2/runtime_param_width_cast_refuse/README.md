# Runtime parameter-width cast refusal

This fixture keeps the runtime cast `AW'(i_off[7:6])` loud when `AW` is a
localparam alias of the module parameter `W`. IEEE 1800-2023 §6.24.1 requires
the cast width to be applied at each elaborated parameter point; the current
runtime evaluator does not retain that alias width without risking a default-
point result. The extractor therefore refuses
`ConversionExpression:parameter-dependent-width` for `W=2`, `W=3`, and `W=8`.

Icarus Verilog 13.0 and, when licensed, Xcelium 24.03-s004 rows cover a known
input, a single unknown bit (`8'hx5`), and an all-high-impedance input
(`8'hzz`).
