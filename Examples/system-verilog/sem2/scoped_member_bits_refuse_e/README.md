# Scoped-member `$bits` admission refusal

This neutral source uses a package-scoped packed struct and asks for
`$bits(header_zero.sequence_f)` in a package `localparam`. IEEE 1800-2023
§20.6 defines `$bits` as a constant expression, and §7.2 defines the packed
struct member layout. The ordinary canonical-E route reaches an earlier
package-aggregate admission wall. It refuses during defaults elaboration
instead of evaluating a second expression language or dropping the member
selection.

The exact refusal is

```
decl 'a': package-scoped parameter 'p_consts::W'
package parameter 'p_consts::header_zero' is not bound: aggregate default shape is unsupported
package parameter 'p_consts::W' is not bound: it reads 'p_consts::header_zero', which is not bound
```

The approved Slang envelope resolves `header_zero` to 12 bits and its
`sequence_f` member and `$bits` result to 8 bits. Icarus Verilog 13.0 instead
elaborates the module ports as 12 bits and matches four 12-bit known/X/Z rows.
This simulator disagreement is recorded without choosing an oracle result.
Xcelium 24.03-s004 was attempted through the pinned executable, but this
machine had no checkoutable Xcelium license, so no Xcelium oracle result is
claimed.
