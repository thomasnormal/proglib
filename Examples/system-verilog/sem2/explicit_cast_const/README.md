# explicit_cast_const

A package-scoped 3-bit enum member is explicitly cast to `int` in a typed
`localparam`, then used as the width of a sized cast.  The extractor preserves
both source-shaped cast boundaries; the constant evaluator applies IEEE
1800-2023 §§6.19, 6.24.1 and 11.2.1 at each parameter point.  The fixture
covers known and x-valued inputs against Icarus and the canonical Lean runner.
