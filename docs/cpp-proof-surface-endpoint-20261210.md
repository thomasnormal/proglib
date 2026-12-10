# C++ proof-surface endpoint

This endpoint was measured on public `origin/master`
`222cb79ae6d36ea3c0e3e8a0cbd40fd6bdfdc9db` at
`2026-12-10T02:17:19Z`. The permanent five-row runner used its prescribed
200,000 fuel bound, the pinned Clang 21.1.8 frontend, native O0/O2 runs, and
the sanitizer command.

| source construct | current verdict | native result | model boundary |
| --- | --- | ---: | --- |
| `while` with `break`, `continue`, and `return` | TIMEOUT | exit 3 | model fuel exhausted at 200,000 |
| `for` with an init-scope scalar object | TIMEOUT | exit 6 | model fuel exhausted at 200,000 |
| short-circuit operators with effects on both sides | MATCH | exit 1 | source-derived model and native runs agree |
| by-value class argument with copy and move constructors | REFUSE | exit 4 | C++ construction semantics are not converted |
| destructor-bearing scope exits | REFUSE | no native run claimed | user-provided C++ destructor is not converted |

The source hashes are retained in `harness/cpp_proof_surface/rows.json`.
The permanent class matrix (`146fe084e`) and destructor-flow matrix
(`618864426`) keep their refusal boundaries. The admitted scalar update paths
(`ec306cf8a`, `79742e8a`) and the statement status note (`05f15b97b`) remain
the design references, but this current replay does not claim their earlier
three-row MATCH count because two rows timed out at the fixed runner bound.

This endpoint records the runner result and does not claim general C++ class,
lifetime, or loop semantics. The next implementation or measurement item must
explain the current timeout before changing the bound or widening admission.

