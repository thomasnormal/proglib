# `$bits` of a module input in a constant context wall

Date: 2026-12-19

The neutral clean-room source `bits-undeclared-signal.sv` declares an 8-bit
module input `a`, then uses `localparam int W = $bits(a)` and assigns `b = a`.
The approved Slang extractor succeeds and retains the `$bits` call. The
ordinary `load_design_sv2` route refuses before instantiation with this exact
message:

```
our defaults elaboration disagrees with the envelope's `resolved` metadata
(Lean vs slang differential):
localparam 'W': $bits/$size of undeclared signal 'a'
```

This is a loader/elaboration differential wall. IEEE 1800-2023 §20.6.2
defines `$bits(expression)` from the expression's self-determined type. The
input has a declared packed width, so this source is a concrete case for the
module-input argument tier. No simulator or admission result is claimed here.
The current boundary must remain a loud refusal until the parser-native
`$bits` argument is resolved from the declared input type, with differential
rows for known, x, and z values.
