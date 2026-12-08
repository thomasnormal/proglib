# Multi-`always_ff` writer deviation design

## Scope and current parser boundary

The source family is a module containing two parser-native
`always_ff` processes that write one variable. The clean-room scalar witness
is `wall_multiple_always_assigns.sv` from the 2026-12-03 handoff. IEEE
1800-2023 §9.2.2.4 requires a variable written by an `always_ff` procedure to
not be written by another process. The scalar witness violates that rule.

The approved Slang frontend reports the analysis diagnostic
`MultipleAlwaysAssigns` with the message that variable `q` driven by an
`always_ff` procedure cannot be written by another process. The extractor must
retain Slang's parser tree and diagnostic. The current frontend path needs
`--allow-diagnostics` to retain an envelope for this illegal source. No
frontend option currently downgrades this analysis diagnostic into a legal
source. If a future Slang option changes that fact, the option and its exact
diagnostic behavior must be recorded before this design is implemented.

## Named deviation and envelope status

The deviation is named `multi-always-ff-writer` and cites IEEE 1800-2023
§9.2.2.4. The envelope carries the deviation per affected variable, including
the variable's parser path and the participating process paths. The loader
prints the deviation in every status report, ordinary census result, run
summary, and theorem or receipt that mentions the design.

An envelope without this construct remains byte-identical to the current
envelope. A design that carries the deviation is never silently treated as a
single-writer design. The status is a user-visible property of the loaded
design and survives hierarchy and generate expansion.

## Meaning of an admitted process

Each admitted process keeps its parser-shaped body and has the meaning of the
corresponding `always @(edge)` process under IEEE 1800-2023 §§4.6, 4.7, 9.4.2,
and 10.4.2. The deviation changes the legality gate for the writer relation.
It does not create a second sequential semantics or lower either process into
an assignment to a shared scalar.

Two nonblocking writes to the same element in one time step remain a
scheduling race. The model emits an obligation over every admissible active
and nonblocking-update order and prints a loud status. It never chooses the
last source-order write and never returns a value when the specification does
not permit all such orders. An assumption such as “the two ports never write
one address in one cycle” discharges the obligation for a memory design.

For an unpacked memory, two writes overlap when their longest static prefixes
overlap under IEEE 1800-2023 §11.5.3. Literal writes to disjoint constant
words have disjoint prefixes and do not create an obligation. A dynamic index
has the memory object as its longest static prefix and overlaps another write
to that object unless a proof establishes disjoint addresses for the current
cycle. Simultaneous edges are included in the obligation.

## Other write shapes

Whole-variable writes from two `always_ff` processes are the direct deviation
case and create an overlap obligation. Part-select writes use the same
longest-static-prefix relation. Disjoint constant slices may be discharged as
non-overlapping. Overlapping slices, a whole write paired with a slice, and
dynamic bases create the obligation.

Blocking writes in an `always_ff` process violate the separate blocking-write
restriction of §9.2.2.4. They remain a loud refusal until that restriction has
its own named deviation and exact scheduling design. A multi-writer deviation
does not authorize blocking writes.

## Differential row matrix

The audit package uses neutral clean-room sources and leaves the downstream
source unchanged. Each row runs through Slang, canonical E at the permitted
boundary, Icarus Verilog 13.0, Xcelium 24.03-s004, and the reference simulator
when its gate accepts the construct.

| row | required observation |
|---|---|
| two memory writers, different constant addresses | both simulators' source traces, no overlap obligation |
| same address, same data | source traces plus an explicit same-address obligation |
| same address, different data | no selected value, obligation over every write order and four-state resolution |
| dynamic x address | no guessed address, obligation or loud unresolved status |
| reset with two writers | reset and first-edge rows, including x/z reset, with overlap classified per address |
| reversed source order | unchanged obligation set, demonstrating no source-order selection |

The scalar witness remains a source-accepted/Icarus versus Xcelium-divergent
boundary until the reference gate supplies a defined deviation row. The
disagreement is recorded and never resolved by copying one simulator's value.

## Conservativity and audit package

The previous definition refuses every multi-`always_ff` writer. The candidate
must prove that every design accepted before this change has byte-identical
envelopes, statuses, and rows. The only newly admitted envelopes are those
carrying the explicit deviation field. Designs with the field but without a
discharged overlap obligation do not produce a value theorem.

The implementation package requires the parser/diagnostic decision, envelope
schema and status output, the canonical process relation, memory-prefix
overlap obligations, all rows above, and an audit report with fresh simulator
versions and hashes. No semantic implementation starts from this design note.
