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

## Assignment-context conversion

For an assignment-context expression, the evaluator first computes the source
expression at its self-determined width, then applies IEEE 1800-2023 §§6.11 and
11.8 at the destination width. A signed source is sign-extended before any
two-state `squash2` conversion; unsigned sources use zero extension. The same
ordering is used for scalar signals, memory elements, and automatic locals, so
the parser-shaped runtime route and the canonical `Expr2` route do not carry
separate sizing rules. Dynamic or unresolved signedness, unsupported geometry,
and unresolved scheduler forms remain loud refusals.
