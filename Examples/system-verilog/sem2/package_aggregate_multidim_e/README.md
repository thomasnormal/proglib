# Multidimensional packed package aggregate element reads

This neutral regression checks a package constant with two packed dimensions,
`logic [1:0][3:0]`, read from a constant function and directly in a value
expression. IEEE 1800-2023 §§11.2.1, 13.4.3, and 26.3 require the selected
outer elements to retain their four-bit values. The literal is
`8'b10100101`, so `ARR[0] = 4'b0101` and `ARR[1] = 4'b1010`, giving
`y = 12'b010110100101`.

Icarus Verilog 13.0 produces the matching row. No Xcelium oracle result is
claimed because the bounded probe was unavailable or timed out.
