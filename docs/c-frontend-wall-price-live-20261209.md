# Live C frontend wall price

The pinned C1 survey has 31 `not-parsed` rows. The approved Clang 21.1.8
frontend rejects them before envelope production, so no Lean semantic verdict is
claimed. The first diagnostics classify the rows as follows.

| frontend class | rows | representative sources |
| --- | ---: | --- |
| invalid or undeclared identifiers in the source | 15 | `20000112-1.c`, `20000314-3.c`, `20000412-3.c` |
| function definitions in an invalid declaration context | 5 | `20000412-3.c` and related rows |
| GNU asm or extension spellings rejected by the pinned profile | 3 | `20000717-3.c`, `20000726-1.c` |
| variable-length arrays in records, rejected by Clang | 3 | `20000412-3.c`, `20020412-1.c`, `20040308-1.c` |
| other pinned-profile diagnostics | 5 | `20000112-1.c`, `20040709-3.c` |

These rows are outside the model denominator as parser rejections. Their native
compiler result is not compared because the approved parser did not produce the
input envelope required by the semantics. Extending the extractor to recover
from Clang diagnostics would violate the parser-native, no-drop rule.

No semantic change or survey flip is claimed. A future frontend item must first
show that the pinned parser accepts an unchanged source while the extractor
fails, then repair ingestion with a parser-node-preserving row. A Clang-rejected
source remains `EXTRACT`, not `REFUSE` or `MATCH`.
