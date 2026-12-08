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

## General write-collision rule

This is one rule for `always_comb`, `always_ff`, and `always_latch`. IEEE
1800-2023 §9.2.2.2 gives the no-other-process writer restriction for
`always_comb`, §9.2.2.4 gives it for `always_ff`, and §9.2.2.3 gives it for
`always_latch`. These are legality and intent rules. They do not define a new
value computation. Each parser-shaped block means the corresponding plain
`always` process with its event control and the standard active and NBA
regions.

The named deviation extends the static-prefix check to a run-time bit
relation. IEEE 1800-2023 §11.5.3 supplies the longest static-prefix rule for
selects. Statically disjoint bits discharge the collision obligation by
computation. For `mem[a]` and `mem[b]`, the run-time relation is `a = b`,
including four-state index resolution. A dynamic index leaves one named
residual unless the design contract proves the addresses cannot coincide.
Overlapping part-selects and a whole-variable write use the same bit-
intersection relation. Different enables on one whole variable still overlap
when both enables can be true in one time step.

The relation is about writes only. A process that reads a bit another process
writes with a nonblocking assignment in the same step creates no collision
obligation. That is ordinary sequential logic under §§4.6, 4.7, and 10.4.2.
Read/write behavior that a physical memory leaves undefined belongs to the
design contract and is not invented by this language-level rule.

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
corresponding plain `always` process under IEEE 1800-2023 §§4.6, 4.7, 9.4.2,
and 10.4.2. The deviation changes the legality gate for the writer relation.
It does not create a second sequential semantics or lower either process into
an assignment to a shared scalar.

Two nonblocking writes to the same element in one time step remain a
scheduling race. The model emits an obligation over every admissible active
and nonblocking-update order and prints a loud status. It never chooses the
last source-order write and never returns a value when the specification does
not permit all such orders. An assumption such as “the two ports never write
one address in one cycle” discharges the obligation for a memory design.

For an unpacked memory, two writes overlap at run time when their selected
bits intersect under IEEE 1800-2023 §11.5.3. Literal writes to disjoint
constant words have disjoint prefixes and do not create an obligation. A
dynamic index has the memory object as its longest static prefix, so the
generated obligation names the address equality needed to prove disjointness.
Simultaneous edges are included in the obligation.

## Other write shapes

Whole-variable writes from two `always_ff` processes are the direct deviation
case and create an overlap obligation. Part-select writes use the same
longest-static-prefix relation. Disjoint constant slices may be discharged as
non-overlapping. Overlapping slices, a whole write paired with a slice, and
dynamic bases create the obligation.

Blocking writes in an `always_ff` process violate the separate blocking-write
restriction of §9.2.2.4. They remain a loud refusal until that restriction has
its own named deviation and exact scheduling design. A multi-writer deviation
does not authorize blocking writes. A blocking write in another process is
still a write collision when its selected bit intersects an admitted process's
write. A continuous driver together with a procedural variable writer remains
a separate §6.5 mixed-driver refusal.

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

The audit matrix also includes disjoint static bits, dynamic indices,
overlapping part-selects, a whole-variable write under different enables, an
`always_ff` plus `always_comb` writer, an `always_ff` plus continuous driver,
blocking versus nonblocking writes, and a process that only reads a written
bit. The last case must produce no write-collision obligation. The continuous
driver case remains a §6.5 refusal.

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
