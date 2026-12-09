# Live long-double literal wall price

The refreshed pinned C1 survey has two sole dynamic refusals for
`long double floating literal`. Both unchanged sources compile and run under
Clang 21.1.8 C23 and GCC C2x at `-O0` and `-O2`, with exit status zero in all
four native runs. Clang ASan plus UBSan with `-fno-sanitize-recover=all` also
exits zero without a diagnostic.

| source | sha256 | native Clang/GCC O0/O2 | model |
| --- | --- | --- | --- |
| `20030914-1.c` | `e1144646acfaeec16469f32204884f69f82ad0cc575d06c40efb0a8baf6f2954` | 0 / 0 / 0 / 0 | refusal: long double floating literal |
| `20040208-1.c` | `f11de4efa0ce2f338deead8aaf7b245ee684e2f17001dcdef59075a0ae8078af` | 0 / 0 / 0 / 0 | refusal: long double floating literal |

The first row exercises a long-double argument, aggregate parameter, addition,
and return. The second exercises hexadecimal long-double literals and
underflow-range multiplication. The refusal is intentional at
`LeanModels/C/C23/Expr.lean`: the parser-native 80-bit `long double` type has
no exact value representation in the current evaluator, which admits only the
32-bit and 64-bit floating models. C23 §6.3.1.5 and §6.4.4.2 require the
implementation-defined long-double representation and conversion behaviour to
be respected. A binary64 approximation would change defined results and is not
an admissible tier extension.

This price closes the current wall without a semantic change. A future
implementation needs a parser-native 80-bit value model, exact conversions,
comparison and arithmetic rows, and a conservativity proof for existing
float32/float64 paths. The two native rows are retained as the falsification
battery for that work.
