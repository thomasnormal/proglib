# Qualified package constant function in E

This clean-room source keeps a package function and a qualified call in a typed localparam under IEEE 1800-2023 §13.4. Slang’s resolved subroutine symbol is retained in the envelope, and canonical E evaluates the function body in the constant context. The three parameter points produce widths `1`, `3`, and `4`, matching Icarus Verilog 13.0 and Xcelium 24.03-s004.
