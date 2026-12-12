# `inside` expression wall

The parser-native `InsideExpression` is retained in the envelope and the
ordinary route reports a named refusal. Xcelium 24.03-s004 accepts the source
and returns `1, 1, 0, x` for known and unknown subjects. Icarus Verilog 13.0
retains its frontend refusal for the source. The implementation design is in
[docs/sv-finite-set-and-concatenation.md](../../../docs/sv-finite-set-and-concatenation.md).
