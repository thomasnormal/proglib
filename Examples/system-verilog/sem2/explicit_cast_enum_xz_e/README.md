# Explicit-cast arithmetic over unknown-valued enum members

This fixture keeps the source-shaped arithmetic over package enum members whose
declared values contain `x` or `z`.  The extractor must refuse each explicit
cast with `ConversionExpression:Explicit` instead of emitting the arithmetic
`Resize` node used for known enum values.  The refusal is required by the
constant-context evaluator because the enum values are not known constants.

The source still has defined simulator behavior.  Icarus 13.0 and Xcelium
26.09 both report `i=0 -> x=1,z=1` and `i=f -> x=0,z=0`.  Those rows document
the source semantics and do not turn the refused front door into an admitted
design.
