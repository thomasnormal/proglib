# C1 v2 conservativity review note

The retained evaluator is exposed as `evalExprLegacy` in
`LeanModels/C/C23/Pnvi.lean`. It independently defines the unchanged parser
integer-literal arm and refuses every other node until that old arm is retained
explicitly. `legacyConservativityClass` is a decidable AST `Bool` predicate,
and `evalExpr_legacy_conservative` proves equality with the current evaluator
on that retained class by unfolding the evaluator equation. `lake build
c-torture-run` compiles this theorem and the interpreter.

This is the first retained fragment of the previous definition. The broader
C1 v2 audit remains held until every changed evaluator family has an
independent legacy arm or an explicitly recorded refusal boundary.
