# C1 v2 conservativity review note

The retained evaluator is exposed as `evalExprLegacy` in
`LeanModels/C/C23/Pnvi.lean`. Its current theorem is deliberately recorded for
the independent audit to inspect. The definition aliases the existing
`evalExpr`, and `evalExpr_legacy_conservative` is proved by `rfl` under the
decidable `pnviChangedExpr = false` class.

This receipt does not claim that the alias is a sufficient replacement for a
structurally retained pre-change evaluator. The audit request asks the auditor
to decide whether the retained definition, explicit class, and compiled
non-trivial instance satisfy the conservativity requirement. C1 v2 remains
held until that review is resolved.
