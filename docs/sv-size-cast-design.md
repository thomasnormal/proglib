# SystemVerilog size-cast admission

The canonical value route retains an explicit sized cast as the parser-shaped
`sizeCastName` call until `Param2.instExpr2` selects its operand signedness.
A declared signal or select has no constant-context `ctype`, but an ordinary
SystemVerilog packed signal is unsigned unless the parser preserves a signed
cast around it. The value route therefore treats only an operand found in the
instantiated declaration-element table as unsigned; conversion wrappers such as
`Squash2`, `Resize`, and `SignedResize` are traversed to reach that source
signal. It continues to use `constSigned?` for parser-preserved signed operands
and `ctype` for genuine constant operands. The cast then applies `resize` or
`resizeSigned` at the explicit width, preserving all four-state bits before a
2-state `Squash2` boundary removes x/z.

This is the narrow admission for IEEE 1800-2023 §6.24.1. User-function calls,
constant-context dynamic selects, and operands whose signedness is not available
remain loud refusals rather than being inferred from source text.
