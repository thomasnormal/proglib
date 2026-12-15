# Automatic function call in a procedural expression

The clocked process calls an automatic function with a bounded loop on the
right-hand side of `$display`. IEEE 1800-2023 §§13.4 and 10.4 define the call
and automatic lifetime; the current retained procedural tier does not model
the function frame, so extraction refuses the function declaration and the
call as named `SubroutineSymbol:Subroutine` and `CallExpression` nodes.

The source is legal and both Icarus Verilog 13.0 and Xcelium 26.09-s001 print
`R=101z100x` for the x/z argument. No legal answer is changed by this fixture;
it records the loader boundary for the next function-family slice.
