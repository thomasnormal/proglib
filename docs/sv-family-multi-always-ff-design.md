# General multi-process writer deviation design v3

## Decision and scope

This package covers a general multi-process-writer deviation for IEEE
1800-2023 §§9.2.2.2 (`always_comb`), 9.2.2.3 (`always_latch`), and 9.2.2.4
(`always_ff`). Those clauses impose writer-legality and intent restrictions. The
package removes that legality gate for a named source construct and prints the
departure wherever the construct appears. It introduces no value semantics.

A design without the deviation keeps the current envelope bytes, loader status,
and behavior. A design with the deviation carries `general-multi-process-writer`
with the affected variable or lvalue paths and the departed clause numbers.
Every loader status, run result, receipt, and theorem-facing report prints that
status. Hierarchy and generate expansion preserve it.

The meaning of each admitted process is the existing meaning of its
parser-shaped process with the corresponding event control. The process body is
not lowered into another construct. The active-region choices follow IEEE
1800-2023 §§4.6 and 4.7. Nonblocking updates preserve their issue order inside
one process under §10.4.2, while updates from different processes remain
available to the existing scheduling relation.

The deviation applies to writes. A process that only reads a bit written by a
nonblocking assignment in the same step remains ordinary sequential logic and
creates no writer obligation. Read/write behavior left open by a physical
memory belongs to that design's contract.

## Parser and diagnostic boundary

Slang remains the approved parser. Its analysis pass reports
`MultipleAlwaysAssigns` for the writer restriction. The current analysis also
names `MixedVarAssigns` for §6.5 mixed continuous and procedural variable
assignments, `MultipleContAssigns` for repeated continuous drivers,
`InputPortAssign` for §23.3.3.2, and `AlwaysWithoutTimingControl` for §9.2.2.1.
Only `MultipleAlwaysAssigns` is owned by this deviation. `MixedVarAssigns`,
`MultipleContAssigns`, and every unrelated error remain refusals.

The extractor compares the complete error-severity analysis set with the
explicit allow-list before retaining an envelope. The allow-list contains
`MultipleAlwaysAssigns` for this package. The extractor never uses a blanket
allow-diagnostics switch. A source with two allowed writers and a later input
port assignment retains both Slang diagnostics in the evidence path and refuses
under the normal path. A source with only the unrelated error also refuses.
Slang continues analysis over the elaborated tree, so later variables and later
diagnostics participate in that comparison.

Route A uses the pinned, unpatched Slang tree and its diagnostic names. A
patched Slang route would require a pinned upstream revision, a repository patch
file, an extractor record of both revision and patch set, and byte-identical
comparison against unpatched envelopes over the corpus. Route A has the smaller
trusted surface and is selected.

## Existing relational semantics

The implementation reuses the definitions already present in the repository.

* `LeanModels.Sv.Scheduler.oneStep` is the one-step relation over active and NBA
  scheduler states. `TerminalPath` quantifies its finite paths.
  `ScheduleConfluence.diamond` is the existing local order-join condition, and
  `ScheduleConfluence.terminal_unique` proves equal terminal states for every
  admissible path under that condition.
* The Sem2 route uses `Runs2` with a `ScheduleOracle`. `Deterministic2` states
  equality of traces for every pair of schedules. `Runs2.functional` handles
  fuel uniqueness at one schedule, while `Deterministic2` handles the
  cross-schedule property.
* `SlotState.refusal` is the existing loud status field. `SchedulerTerminal`
  treats a refusal as terminal, so a schedule race reaches a status rather than
  an invented value. The executor continues to print that status for a
  same-bit, different-data step.
* `commitNba2` is the existing NBA commit. `NbaDisj`, `nbaStep_comm`,
  `commitNba2_swap`, and `commitNba2_perm` already prove commutation for
  disjoint update windows and families of disjoint process queues.

The deviation reuses these relations and statuses. It adds no collision
relation, race resolver, source-order preference, or second scheduler.

## Derived write sets and order independence

The write set of one lvalue is derived from the existing resolver. In Sem2,
`resolveLhs2` returns `(String × Option (Nat × Nat))`. An identifier resolves to
its full signal window. A slice resolves to its declared window. An indexed
write evaluates its index with `evalExpr2` and resolves a literal in-range
index to its element window.

An x/z index and an out-of-range index resolve to `none`, which is the existing
no-write result. The statement still evaluates its RHS before the write is
omitted. This is the current single-writer behavior and remains the behavior of
a writer in this package. `LVec.insertAt` is the existing bit update for a
resolved window. The derived write set is the set of `(signal, bit)` positions
updated by those existing operations. Two writes overlap exactly when their
derived sets intersect.

The semantic condition for a defined step is order independence. Every
admissible active-event order and every permitted NBA commit order must produce
the same observable terminal state. The following are lemmas about that
condition.

* Disjoint derived write sets imply order independence. The existing
  `NbaDisj` and `commitNba2_perm` lemmas discharge the NBA part.
* If the two writes cannot both be enabled, every admissible order has the same
  result.
* If the writes overlap and their four-state data are equal at every shared
  bit, every admissible order has the same result and that data is the value.

A statically disjoint write window is discharged by the first lemma without
user work. A generated family with parameter `N` keeps its loop and symbolic
index in the envelope. The proof relates distinct generated indices to
`NbaDisj` and never unrolls the loop.

When a same-bit write carries different data, the relation allows the outcomes
of its admissible orders. The executor emits the existing `SlotState.refusal`
race status and emits no selected value. A differential row records the set of
values permitted by the relation. Each simulator result must belong to that
set. A simulator result never becomes the definition by itself.

## Construct matrix

The audit packet contains one result for every row below. Each row prints the
Slang version, Icarus Verilog 13.0 version, Xcelium 24.03-s004 version, and the
single pinned reference simulator used by that command.

| row | required result |
|---|---|
| two `always_ff` writers to disjoint static bits | defined result, no writer obligation |
| two `always_ff` writers to different constant memory elements | defined result, no writer obligation |
| two `always_ff` writers to one element with equal four-state data | defined result equal to that data |
| two `always_ff` writers to one element with different data | existing race status, no value, allowed-value set recorded |
| two `always_ff` writers with dynamic indices | derived overlap classification, with one residual such as `a ≠ b`, not-both-enabled, or equal data |
| x/z index | existing single-writer no-write result, then the existing schedule relation |
| out-of-range index | existing single-writer no-write result, then the existing schedule relation |
| overlapping part-selects | derived bit-set intersection and the existing order condition |
| whole-variable writes under different enables | order condition when both enables can hold |
| two `always_comb` writers | same general rule and printed §§9.2.2.2 deviation |
| two `always_latch` writers | same general rule and printed §§9.2.2.3 deviation |
| `always_ff` plus `always_comb` writer | same general rule and both departed clauses printed |
| `always_ff` plus `always_latch` writer | same general rule and both departed clauses printed |
| blocking writes in two `always_ff` blocks | active-region order relation, with no invented blocking-write refusal |
| blocking and nonblocking writers together | existing active/NBA relation and order condition |
| procedural writer beside a continuous variable driver | §6.5 `MixedVarAssigns` refusal remains |
| process reads a bit another process writes by NBA | ordinary sequential logic, no writer obligation |
| reset and first edge | reset rows retain x/z values and classify writes through the same relation |
| reversed source order | unchanged relation, status, and allowed-value set |

For rows whose standard result is order-open, Icarus and Xcelium observations
are membership checks against the relation's allowed set. The audit does not
copy either simulator's source order or value into the semantics.

## Conservativity and audit package

The previous loader refused every multi-process writer. The candidate must
show byte-identical envelopes, statuses, and rows for every design accepted by
that loader. Only envelopes with the named deviation become newly admitted.
The deviation status remains printed when an order condition is unresolved.

The audit package contains parser evidence for the complete diagnostic
allow-list, the envelope and status schema, the source-shaped process relation,
derived lvalue write sets, the existing order-independence lemmas, and the full
matrix above. It includes a fresh 40-row battery per construct family, both open
simulators, the pinned reference simulator, tool versions, source hashes, and
conservativity comparisons.

The marker for this document is `MULTI-WRITER DESIGN v3 READY`. No parser,
envelope, semantics, or fixture implementation starts from this document. The
implementation remains held until the owner accepts the design and
`MASTER-RED CLEAR` is present.
