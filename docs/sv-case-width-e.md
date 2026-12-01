# Canonical E case-width plan

IEEE 1800-2023 clause 12.5 sizes the case expression and every case-item expression to the widest self-determined operand width at the instantiated parameter values. Canonical E currently evaluates the source-shaped case arms without that comparison context. A parameterized case can therefore compare a value at the default-point width after instantiation changes the width.

The temporary containment is a named `CaseStatement:width` refusal for a design whose case operands would be narrower than the instantiated comparison width. It is raised during canonical-E instantiation. Designs without a case and designs whose operands already have a common instantiated width keep the existing route.

## Implementation order

1. Add one case-width function beside the existing expression-width helpers. It computes the maximum self-determined width of the subject and all item expressions at the instantiated environment. The default-point width is never used for this decision.
2. Add one operand evaluator that applies the case comparison context to the subject and item expressions. Memory-free expressions use the exact `fitExpr2` and `evalPure2` path. Expressions that read memory use the E evaluator at the same context and check that the resulting vector has the requested width. The evaluator reports the named `CaseStatement:width` refusal when the route cannot establish that width.
3. Use that evaluator in the source-shaped E arms `combCaseBranch`, `execStmtFuel`, `execStmtFuelExact`, and `execImplicitStmtFuel`. Retain each current arm as a V0 definition and prove equality for case-free statements. The old definitions remain available for the conservativity theorem.
4. Thread the same context through the SeqCycle view model. `caseHitsV`, `evalMemExprList_eq`, case selection, and their bridge lemmas must use the instantiated case width. Re-prove the pure-expression congruence and selection lemmas in `SeqCycle.lean` and the approximately 25 case sites in `SeqCycleObl.lean`.
5. Update the five case sites in `NdStep`, `NdFootprint`, and `CoreMemResume` so the relational and executor paths use the same source-shaped evaluator. No route may retain a second case-width meaning.
6. Delete the temporary instantiation gate only after the bridge theorems compile. Restore the ordinary loop admission checks and state the refinement and conservativity theorems against the retained V0 definitions.

## Rows and receipts

The fixture family covers unsigned, signed, casez, and cast subjects at widths 4, 8, 40, and 70, with x/z stimuli. The canonical-E rows currently match at widths 4 and 8 and carry the named refusal at widths 40 and 70. After the redesign, all supported rows must match Icarus Verilog 13.0 and Xcelium 26.09-s001. The refusal register entry and the canonical-E rows land with the implementation commit. The retained V0 route gets a theorem showing equality whenever the case-width condition holds.

## Estimate

The local case evaluator and the four execution arms are a small change. The dominant work is the SeqCycle bridge and obligation rebuild, followed by the five relational sites. Based on the audit's measured rebuild cost, budget three to five focused days with one intermediate receipt after the E and SeqCycle definitions compile. The temporary refusal remains in force until the final bridge theorem and differential rows are green.
