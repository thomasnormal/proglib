# Parameter-expression acceptance

This source-shaped receipt exercises a package `localparam` conditional
constant expression with `$clog2` under IEEE 1800-2023 §§6.20.2, 11.2, and
27.4. The approved Slang envelope preserves the package and parameter
expression, and canonical E accepts the design with a six-bit output. Icarus
Verilog 13.0 and readiness-gated Xcelium 24.03-s004 provide the same eight
comparison rows, including unknown and high-impedance inputs. This fixture
records the accepted boundary; it does not claim the separate private design's
constant-context refusal.

Run the receipt with
`python3 Examples/system-verilog/sem2/parameter_expression_e/check.py`.
