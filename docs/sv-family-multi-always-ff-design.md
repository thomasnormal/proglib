# General multi-process writer deviation design v4

## Decision and scope

This package covers a general multi-process-writer deviation for IEEE
1800-2023 §§9.2.2.2 (`always_comb`), 9.2.2.3 (`always_latch`), and 9.2.2.4
(`always_ff`). Those clauses impose writer-legality and intent restrictions. The
package removes that legality gate for a named source construct and prints the
departure wherever the construct appears. It introduces no value semantics and
no second collision semantics.

A design without the deviation keeps the current envelope bytes, loader status,
and behavior. A design with the deviation carries
`general-multi-process-writer` with the affected parser lvalue paths and the
departed clause numbers. Every loader status, run result, receipt, and
theorem-facing report prints that status. Hierarchy and generate expansion
preserve it.

Each admitted process keeps its parser-shaped body and has the existing meaning
of its corresponding plain `always` process. Active-region choices follow IEEE
1800-2023 §§4.6 and 4.7. Nonblocking updates preserve their issue order inside
one process under §10.4.2. The deviation changes legality and reporting only.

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

## Existing relations and the missing race status

The repository already has the relations from which this deviation must be
derived.

* `LeanModels.Sv.Scheduler.oneStep` is the one-step relation over active and NBA
  scheduler states. `TerminalPath` quantifies its finite paths.
  `ScheduleConfluence.diamond` and `ScheduleConfluence.terminal_unique` state
  the order-join and terminal-uniqueness properties for a design that supplies
  them.
* The Sem2 route uses `Runs2` with a `ScheduleOracle`. `Deterministic2` states
  equality of traces for every pair of schedules. `Runs2.functional` proves
  fuel uniqueness at one schedule.
* `NbaDisj`, `nbaStep_comm`, `commitNba2_swap`, and `commitNba2_perm` prove
  commutation for disjoint NBA update windows and process queues.

There is currently no procedural-race refusal status. `SlotState.refusal` is a
generic terminal field used for unsupported constructs and duplicate continuous
drivers. The source-shaped scheduler race currently enumerates both terminal
stores, so this design does not relabel `SlotState.refusal` and does not claim
that a race already produces a refusal.

The first implementation item, after design acceptance and master clearance, is
a generic status and obligation record derived from the existing relations. The
record is a report value, not a new evaluator or collision mechanism.

```
WriterRaceObligation {
  deviation : general-multi-process-writer
  clauses : List Clause
  process_paths : List ParserPath
  writes : List DerivedWriteWindow
  relation : ExistingScheduleRelation
  result : DefinedValue | OrderOpen
  allowed : ExistingScheduleOutcomeSet
}
```

`DefinedValue` is emitted only after the existing relation proves all admissible
orders agree. `OrderOpen` carries the existing relation's outcome set and the
loud status name `general-multi-process-writer:order-open`. It carries no chosen
value. The report is printed by the executor and surfaced by the loader. The
implementation must connect this record to the existing `oneStep`/`TerminalPath`
and `Runs2`/`Deterministic2` relations. It must not reinterpret generic
`SlotState.refusal` or add a source-order resolver.

## Derived write windows and supported boundary

The write set of one lvalue is derived from the existing resolver. In Sem2,
`resolveLhs2` returns `(String × Option (Nat × Nat))`. An identifier resolves to
its full signal window. A slice resolves to its fixed packed window. An indexed
write evaluates its index with `evalExpr2` and resolves an in-range literal to
one packed element window.

An x/z index and an out-of-range index resolve to `none`, which is the existing
single-writer no-write result. The RHS is still evaluated before the write is
omitted. `LVec.insertAt` is the existing bit update for a resolved window. Two
writes overlap exactly when those existing derived `(signal, bit)` sets
intersect.

`Lhs2` and `resolveLhs2` do not represent unpacked memory cells or nested
unpacked dimensions. The multi-process memory rows, nested-memory rows, and
claims about different unpacked memory elements are deferred until the parser
and resolver have a source-shaped representation for them. The existing
`UnpackedDecl:rank` boundary remains unchanged by this design.

## Order condition and single-result discharge rows

The semantic condition for a defined step is order independence. Every
admissible active-event order and every permitted NBA commit order must produce
the same observable terminal state. The following are separate lemmas about
that condition.

For a fixed pre-step state and stimulus, the allowed outcome set is the
terminal observation set of the existing relation, written here as
`{ o | ∃ path, TerminalPath path ∧ path is a legal oneStep path ∧ observe path = o }`.
An `OrderOpen` report carries exactly this set. A `DefinedValue` report carries
the sole member of this set after the existing uniqueness theorem proves that
there is one.

* Disjoint derived write sets imply a `DefinedValue`. The existing `NbaDisj`
  and `commitNba2_perm` lemmas discharge the NBA part.
* A row whose enables are mutually exclusive has a `DefinedValue` because only
  one write can occur.
* A row with overlapping windows and equal four-state data has a
  `DefinedValue` equal to that data.
* A row with overlapping windows and different data has one result,
  `OrderOpen`, and an allowed outcome set supplied by the existing schedule
  relation. It never returns a value.

Each dynamic-index condition is therefore its own matrix row. The row with the
assumption `a ≠ b` has `DefinedValue` by disjoint windows. The row with a
mutual-exclusion assumption has `DefinedValue` by one enabled writer. The row
with equal data has `DefinedValue` by equal updates. The row without any such
assumption has `OrderOpen` and a relation-membership result. No row presents a
menu of residual obligations.

## Differential matrix for the supported boundary

The audit packet contains one result for each supported row below. Each row
prints Slang, Icarus Verilog 13.0, Xcelium 24.03-s004, and the single pinned
reference simulator used by its command.

| row | required result |
|---|---|
| two `always_ff` writers to disjoint static packed bits | `DefinedValue`, no obligation |
| two `always_ff` writers to one packed element with equal four-state data | `DefinedValue` equal to that data |
| two `always_ff` writers to one packed element with different data | `OrderOpen`, existing allowed outcome set, no value |
| dynamic packed index with `a ≠ b` assumption | `DefinedValue` by disjoint derived windows |
| dynamic packed index with mutually exclusive enables | `DefinedValue` because one writer is enabled |
| dynamic packed index with equal data | `DefinedValue` equal to the shared data |
| dynamic packed index with no discharge assumption | `OrderOpen` and one relation-membership outcome set |
| x/z packed index | existing single-writer no-write result, then the existing schedule relation |
| out-of-range packed index | existing single-writer no-write result, then the existing schedule relation |
| overlapping packed part-selects with equal data | `DefinedValue` equal to the shared data |
| overlapping packed part-selects with different data | `OrderOpen`, existing allowed outcome set, no value |
| whole packed variable under mutually exclusive enables | `DefinedValue` |
| whole packed variable with both enables and equal data | `DefinedValue` equal to the data |
| whole packed variable with both enables and different data | `OrderOpen`, existing allowed outcome set, no value |
| two `always_comb` writers in the supported packed boundary | same relation and printed §§9.2.2.2 deviation |
| two `always_latch` writers in the supported packed boundary | same relation and printed §§9.2.2.3 deviation |
| `always_ff` plus `always_comb` writer | same relation and both departed clauses printed |
| `always_ff` plus `always_latch` writer | same relation and both departed clauses printed |
| blocking writes in two `always_ff` blocks | active-region relation, no invented blocking-write refusal |
| blocking and nonblocking writers to the same packed window with equal four-state data | `DefinedValue` equal to that data, because the existing active/NBA relation's terminal states agree |
| blocking and nonblocking writers to the same packed window with different data | `OrderOpen` with the existing active/NBA relation's terminal outcome set, no value |
| procedural writer beside a continuous variable driver | §6.5 `MixedVarAssigns` refusal remains |
| process reads a bit another process writes by NBA | ordinary sequential logic, no writer obligation |
| reset and first edge in the supported packed boundary | reset and x/z rows use the same relation |
| reversed source order | unchanged relation, status, and allowed outcome set |

For `OrderOpen` rows, simulator observations are membership checks against the
existing relation's allowed set. A simulator result never becomes the
semantics by itself.

## Conservativity and audit package

The previous loader refused every multi-process writer. The candidate must
show byte-identical envelopes, statuses, and rows for every design accepted by
that loader. Only envelopes with the named deviation become newly admitted.

The audit package contains parser evidence for the complete diagnostic
allow-list, the structured `WriterRaceObligation` schema, supported packed
lvalue write windows, the existing relation-membership outcome sets, and the
full supported matrix above. It includes a fresh 40-row battery for the
supported packed boundary, both open simulators, the pinned reference
simulator, tool versions, source hashes, and conservativity comparisons.
Unpacked-memory rows remain a later package after their parser and resolver
representation exists.

The marker for this document is `MULTI-WRITER DESIGN v5 READY`. No parser,
envelope, semantics, or fixture implementation starts from this document. The
implementation remains held until the owner accepts the design and
`MASTER-RED CLEAR` is present.
