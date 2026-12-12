# Unbased-unsized literal in a constant function

A package constant function returns `'0` into a declared four-bit result. The
ordinary E route evaluates the function in its declaration scope and produces
`0000`, matching Icarus Verilog 13.0 and Xcelium 24.03-s004.
