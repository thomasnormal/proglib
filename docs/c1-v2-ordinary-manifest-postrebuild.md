# C1 v2 ordinary manifest after plugin rebuild

The current 371-row `harness/c_cases.json` manifest was replayed on the held
tip with Clang 21.1.8, GCC 11.5.0, and the rebuilt lane-owned plugins.

| verdict | rows |
| --- | ---: |
| MATCH | 220 |
| REFUSE | 110 |
| EXTRACT | 11 |
| DIVERGE | 22 |
| ORACLE | 8 |

The eight ORACLE rows are the existing GCC/toolchain cases
`zero-preserving-transcendentals-ieee`, `bool-literal`,
`alignof-aligned-typedef-and-array`, `alignof-unevaluated-variable-bound`,
`gnu-alignof-aligned-declaration`, `structured-enum-fixed-underlying-uchar`,
`canonical-empty-scalar-initializer`, and `corpus-c23-bool-1`. No oracle result
is claimed for them.
