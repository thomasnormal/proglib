# C1 S2 parser-native bound identity

This slice carries a small, parser-native subset of VLA bounds from the
structured probe to the envelope. `IntegerLiteral`, `DeclRefExpr`, binary,
conditional, unary, parenthesized, and implicit-cast nodes retain Clang's
same-process `expr_id`; declaration references retain the referenced
`decl_id`. The extractor joins the observation by that identity and refuses an
unsupported child with C23 §6.7.6.2p2. Source offsets remain provenance in a
span and are never a join key.

The focused check is `python3 harness/c_structured_bound_identity_test.py`.
It verifies that the declaration reference in `n + 1` is the parameter's
parser identity, that a call child refuses loudly, and that nested VLA bounds
are refused without truncation. The check passed with the
lane-owned Clang 21.1.8 prefix and the candidate structured probe.

| row | source shape | standard clause | native Clang/GCC result | model result |
| --- | --- | --- | --- | --- |
| `s2_bound_declref_add` | `int a[n + 1]`, then `sizeof a` | C23 §6.7.6.2p5 | O0/O2 return `16` for `n = 3` | extraction identity check passes; no Lean execution result is claimed |
| `s2_bound_call_refuse` | `int a[g()]`, then `sizeof a` | C23 §6.7.6.2p5 | native call returns `8` when `g()` returns `2` | loud extraction refusal naming `CallExpr` and §6.7.6.2p2 |
| `s2_nested_bound_refuse` | `int a[n][m]`, then `sizeof a` | C23 §6.7.6.2p5 | no model result is claimed | loud extraction refusal naming `multiple-variable-array-bounds` |

The slice does not evaluate VLA bounds in Lean. Unsupported parser children
remain refused until their complete node semantics is separately recut and
audited.
