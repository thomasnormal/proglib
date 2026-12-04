# C1 v2 conservativity boundary

The C1 v2 work keeps an independent legacy fragment in
`LeanModels.C.C23.evalExprLegacy`. It covers parser-native integer literals and
refuses every other node until that old evaluator arm is retained explicitly.
No execution route calls the fragment. `legacyConservativityClass` is a
syntactic `Bool` predicate, so the class is decidable from the loaded AST, and
`evalExpr_legacy_conservative` proves equality with the current evaluator for
that class.

This slice changes no execution result. It supplies the retained-definition
contract required before a semantic slice. The intended differences remain
listed by the C1 plan and its audit rows, including static initialization
(`c-audit/audit8/xs01_static_counter.c`), cached VLA reads
(`xv10_sizeof_row_after_change.c` and `xv25_typeof_after_change.c`), and
unspecified bound order (`xv21_param_order_unspec.c`).

The proof was built with `lake build LeanModels.C.C23.Pnvi`. Its only reported
axioms are `propext`, `Classical.choice`, and `Quot.sound`.
