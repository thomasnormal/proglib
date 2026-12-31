# explicit_cast_enum_arith

Package enum constants are combined arithmetically inside fixed explicit size
casts in localparams.  The extractor keeps the arithmetic expression under the
shared `Resize` node, so the constant evaluator applies IEEE 1800-2023
§§6.24.1, 11.6 and 11.8.  The rows cover a positive result, a negative result
represented in four bits, and a non-matching value against Icarus and Lean.
