# Shift-register proof retro triage

This note classifies the generic facts identified by the parameterised
shift-register proof retrospective. The classifications use the current
SystemVerilog library and keep design-specific synchronizer facts out of the
shared layer.

## Generic lemmas

| # | Classification | Owner location or existing name |
|---:|---|---|
| 1 | Already exists under another name | `LVec.toNat?_ofNat` in `Obs.lean`, with modular result |
| 2 | Already exists under another name | `LVec.ofInt_eq_ofBitVec` in `Param.lean`, plus the `BitVec.ofInt` bridge |
| 3 | Already exists under another name | `LVec.width_ofNat` in `Obs.lean` |
| 4 | Take | Add the unsigned bounded `canonInt` theorem in `Param.lean` |
| 5 | Already exists under another name | `LVec.width_extract` in the comb library |
| 6 | Take | Add the width-one extensionality theorem in the LVec library |
| 7 | Already exists under another name | `seqK_lnot_condTrue` in the clocked support layer |
| 8 | Already exists under another name | `seqE_replVec_bit` in the clocked support layer |
| 9 | Take | Add reusable concat, extract-bit, and replicated-extract equations in the LVec library |
| 10 | Take | Add a non-recursive `evalVecM` bridge in `Param.lean` |
| 11 | Already exists under another name | `PType.widthExact_packed_nil` and `PType.widthExact_packed_cons` in the exact-instantiation support |
| 12 | Take | Add the unsigned 32-bit parameter-minus-constant `evalSized` theorem in `Param.lean` |
| 13 | Take | Add the package-parameter constant-step theorem in `Param.lean` |
| 14 | Take | Add symbolic `bindParams`/`bindLocals`/typed-width equations in `Param2.lean` |
| 15 | Take | Add a constant-function `evalGenGuard` theorem in `Param.lean`/`Param2.lean` |
| 16 | Take | Add symbolic declaration, element, memory, and initializer builder equations in `Param2.lean` and `CoreMemExec.lean` |
| 17 | Take | Add the factored time-zero source theorem in `CoreMemExec.lean` |
| 18 | Take | Add the one-dimensional packed element instantiation theorem in the expression-instantiation layer |
| 19 | Take | Add the one-dimensional packed part-select instantiation theorem |
| 20 | Take | Add the parameterized concatenation instantiation theorem |
| 21 | Take | Add the parameterized replication instantiation theorem |
| 22 | Take | Add compile-assignment/read-set equations for the exact route in `CoreMemExec.lean` |
| 23 | Take | Add a public `instantiateE2` parts/decomposition API in `Param2.lean` and `CoreMemExec.lean` |
| 24 | Take | Reuse existing `SeqProfileI.of_B` and obligation facts, then add a generic static-obligation decomposition in `SeqCycle.lean` |
| 25 | Take | Add a reusable `ShapeV` characterization and coherent-view bridge in `SeqCycle.lean` |
| 26 | Already exists under another name | `CoreMemDesign.matV_view` is the current typed-store theorem; generalization remains a follow-up |
| 27 | Take | Add generic settle/edge/NBA/slot equations. Existing `seqE_commit_*` and `slotV_applied` cover only pieces |
| 28 | Already exists under another name | `CoreMemDesign.appliedRow`, `appliedIn_width_row`, `slotV_applied`, and `step_seqI` |
| 29 | Already exists under another name | `EntryTyped`, `initial_coherent`, and `initial_memCoherent` provide the current typed-state foundations |
| 30 | Take | Add a standard `StepOf`/`RunCycleOf`/`RunTraceOf` API and E-native lifting in `SeqCycle.lean` or `SeqCycleInstant.lean` |

## Missing library interfaces

| # | Classification | Owner location |
|---:|---|---|
| 1 | Take | Export equation lemmas or public wrappers for `dimsWidthExact`, `packageDimsWidth`, and `intLit2` in `Param.lean`/`Param2.lean` |
| 2 | Take | Generalize `CoreMemDesign.matV_view` to `matV_of_shapeV` in `SeqCycle.lean` |
| 3 | Take | Add the staged success/refusal decomposition for `PDesign.instantiateE2` |
| 4 | Take | Add process-invariance theorems for `events`, `domains`, `stateReads`, and `crossings` |
| 5 | Take | Add symbolic `evalSized`, `evalConstInt`, `evalVecM`, and `constCallAt` bridges |
| 6 | Take | Consolidate the LVec algebra equations in the shared LVec/observation layer, retaining the existing names as compatibility aliases |
| 7 | Take | Add the single-write `commitNba2` frame theorem and standard two-phase trace API |
| 8 | Take | Add a public parser-shaped process extraction lemma for `pdesign`/`CoreMemProc` in `CoreMemExec.lean` |

The retro does not request a semantics change. These are proved lemmas and
public interfaces over existing definitions. The synchronizer-specific
invariant and delay theorems remain application proofs.
