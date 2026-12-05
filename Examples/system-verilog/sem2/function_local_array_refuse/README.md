# Function-local unpacked-array boundary

This clean-room source exercises an automatic function with a local unpacked
array and a variable element select under IEEE 1800-2023 §§13.4 and 7.4. The
approved Slang extractor retains the function and call node. Canonical E
reaches the function-local assignment and gives the exact loud refusal
`AssignmentExpression:function-local-target`, pinned in Lean.

Icarus Verilog 13.0 and Xcelium 24.03-s004 both provide the five source rows
`0 -> a5`, `3 -> 14`, `8 -> ad`, `x -> xx`, and `z -> xx`. No canonical-E
value result is claimed.
