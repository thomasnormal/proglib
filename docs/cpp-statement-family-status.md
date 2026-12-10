# C++ statement-family status

This status is measured after fetching `origin/master`
`8312a2987192b7c8a9df83d5b0931d559527d440e`. The permanent proof-surface
receipt and the focused batteries are source-derived and use pinned Clang
21.1.8, GCC where the battery requires it, O0/O2, and ASan+UBSan.

| construct | current result | evidence and boundary |
| --- | --- | --- |
| `while` with `break`, `continue`, and `return` | MATCH | `ec306cf8a` admits parser-native scalar increment and `79742e8a` admits scalar compound assignment. The permanent row now executes the loop and preserves the three flow exits. |
| `for` with an init-scope object | MATCH | The same two slices cover the initializer, iteration update, and loop-scope exit for the scalar object row. The scope remains represented by the source `ForStmt` boundary. |
| short-circuit operators with effects on both sides | MATCH | `ec306cf8a` preserves the skipped operand and prefix/postfix update. The row exercises the taken and skipped paths with native agreement. |
| by-value class argument with copy and move constructors | REFUSE | `146fe084e` records eight parser-node combinations for direct, copy, move, parameter, return, temporary, multiple-object, and combined copy/move construction. All remain loud REFUSE or EXTRACT. A copy/move constructor needs distinct object identity, parser-selected constructor dispatch, parameter binding, and lifetime cleanup. |
| destructor-bearing block with `return`, `break`, `continue`, and `goto` | REFUSE | `6188644` records six parser-node combinations for return, break, continue, goto, nested scope, and loop scope. Every row remains the exact user-provided-destructor extraction refusal. Cleanup scope transitions remain a design boundary. |

The three admitted rows are current proof-surface progress. The two remaining
rows have fresh refusal matrices and clause-first lifetime design notes before
implementation. This note records the boundary without weakening either
refusal.

**CPP-STMT STATUS 2026-12-10**
