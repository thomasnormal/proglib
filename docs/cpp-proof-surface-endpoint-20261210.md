# C++ proof-surface endpoint

This endpoint was remeasured on public `origin/master`
`c5b902d311654cc47dba3c1dd1f0c6a2f14f1eda` at
`2026-12-10T04:24:35Z`. The permanent five-row runner used its prescribed
200,000 fuel bound, the pinned Clang 21.1.8 frontend, native O0/O2 runs, and
the sanitizer command. The runner executable was built before the per-row
120-second wall, so compilation time was not counted as model execution.

| source construct | current verdict | native result | model boundary |
| --- | --- | ---: | --- |
| `while` with `break`, `continue`, and `return` | MATCH | exit 3 | source-derived model and native runs agree |
| `for` with an init-scope scalar object | MATCH | exit 6 | source-derived model and native runs agree |
| short-circuit operators with effects on both sides | MATCH | exit 1 | source-derived model and native runs agree |
| by-value class argument with copy and move constructors | REFUSE | exit 4 | C++ construction semantics are not converted |
| destructor-bearing scope exits | REFUSE | no native run claimed | user-provided C++ destructor is not converted |

The source hashes are retained in `harness/cpp_proof_surface/rows.json`.
The permanent class matrix (`146fe084e`) and destructor-flow matrix
(`618864426`) keep their refusal boundaries. The admitted scalar update paths
(`ec306cf8a`, `79742e8a`) and the statement status note (`05f15b97b`) remain
the design references. The earlier timeout result was a runner setup defect
caused by compiling `c-torture-run` inside a per-row wall. With the executable
prebuilt, the fixed 200,000-fuel replay returns the same three MATCH rows.

This endpoint records the runner result and does not claim general C++ class,
lifetime, or loop semantics. The fixed fuel bound and the prebuilt-runner
requirement remain part of the measurement protocol.

