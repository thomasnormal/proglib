# C++ statement-family status

This status is measured after fetching `origin/master`
`8d5502e00164dd3fc011d70193d4d88f184be72e`. The permanent proof-surface
receipt and the focused batteries are source-derived and use pinned Clang
21.1.8, GCC where the battery requires it, O0/O2, and ASan+UBSan.

| construct | current result | evidence and boundary |
| --- | --- | --- |
| `while` with `break`, `continue`, and `return` | MATCH | `ec306cf8a` admits parser-native scalar increment and `79742e8a` admits scalar compound assignment. The permanent row now executes the loop and preserves the three flow exits. |
| `for` with an init-scope object | MATCH | The same two slices cover the initializer, iteration update, and loop-scope exit for the scalar object row. The scope remains represented by the source `ForStmt` boundary. |
| short-circuit operators with effects on both sides | MATCH | `ec306cf8a` preserves the skipped operand and prefix/postfix update. The row exercises the taken and skipped paths with native agreement. |
| by-value class argument with copy and move constructors | REFUSE | The current front door refuses C++ construction or reference-parameter paths. A copy/move constructor needs distinct object identity, parser-selected constructor dispatch, parameter binding, and lifetime cleanup. The failed experiment timed out before it established those facts, so no admission is claimed. |
| destructor-bearing block with `return`, `break`, `continue`, and `goto` | REFUSE | The extractor keeps user-provided destructor nodes outside the current execution tier and emits the exact loud extraction refusal. Cleanup scope transitions remain a design boundary. |

The three admitted rows are current proof-surface progress. The two
remaining rows require their own clause-first lifetime design and fresh
combination batteries before implementation. This note records the boundary
without weakening either refusal.

**CPP-STMT STATUS 2026-12-09**
