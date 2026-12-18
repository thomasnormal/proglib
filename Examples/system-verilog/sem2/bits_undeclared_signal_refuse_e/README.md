# `$bits` on an argument outside the declared-signal tier

This neutral source exercises a `$bits` call on the formal argument `a` while
that call appears in a `localparam` initializer. IEEE 1800-2023 §20.6 defines
`$bits` as a constant expression that returns the bit length of its argument.
The ordinary canonical-E route does not yet carry the declared-signal metadata
needed by this argument form, so it refuses during defaults elaboration rather
than inventing a width or evaluating a second expression language.

The exact refusal is

```
localparam 'W': $bits/$size of undeclared signal 'a'
```

The approved Slang envelope resolves the width to 8. Icarus Verilog 13.0
accepts the source and matches four rows for 0, a known nonzero value, X, and Z.
Xcelium 24.03-s004 was attempted through the pinned executable, but this
machine had no checkoutable Xcelium license, so no Xcelium oracle result is
claimed.
