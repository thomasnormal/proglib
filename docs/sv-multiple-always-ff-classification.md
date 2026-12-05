# Multiple `always_ff` writers classification

Marker: `CLASSIFIED MULTI-ALWAYS-FF wall_multiple_always_assigns.sv`

The clean-room source is `wall_multiple_always_assigns.sv` from the downstream
handoff. It has two clocked processes writing the same scalar variable `q`.
IEEE 1800-2023 §9.2.2.4 requires every variable written by an `always_ff`
procedure, including variables written through a called function, to be
written by no other process. The source therefore violates the `always_ff`
contract even though both clocks are separate and the source is accepted by
some simulators. The ordinary route must keep refusing it until the owner
chooses a named deviation and defines the resulting scheduling semantics.

For an unpacked memory, the relevant overlap is determined by the longest
static prefix rule of §11.5.3. A literal element such as `mem[0]` has a
longer static prefix than a dynamic `mem[idx]`. Two literal, disjoint words
can therefore be checked independently. A dynamic index has the memory
object as its longest static prefix and overlaps another process that writes
the memory object. The clean-room scalar is the unambiguous overlapping case.

Measured on 2026-12-04 with a testbench that toggles both clocks and prints
one row. Icarus Verilog 13.0 (s20250103-64-gdad78d525) accepted the source and
reported `ROW q=1`. Pinned Xcelium 24.03-s004 rejected elaboration with
`*E,MULAXX: Multiple drivers to always_ff output variable q detected`.
Xcelium 26.09-s001 through the reference-simulator gate produced the same
`MULAXX` rejection. Verilator 5.052 accepted the source in lint mode and
produced a binary with `-Wno-fatal`. Its acceptance is a tool behavior and
does not override §9.2.2.4.

An admission under a named deviation would need to state that the design is
outside the `always_ff` single-writer rule, define the permitted event order
when both clocks occur in one time slot, preserve the IEEE active/NBA regions,
and prove that every permitted order satisfies the specification. Picking the
last source-order write would be an unsupported scheduler choice. This item
is classified, not admitted.

## Current-head remeasurement

On 2026-12-05 at public head `f472ec2d4`, the approved extractor required
`--allow-diagnostics` for the illegal source and retained the parser analysis
diagnostic `SlangAnalysis:MultipleAlwaysAssigns`. The ordinary census also
reported the independent `Clock:multiple` boundary. A testbench that toggles
both clocks produced `ROW q=1` on Icarus Verilog 13.0. Xcelium 24.03-s004
rejected elaboration with `*E,MULAXX` for the second `always_ff` writer. These
observations preserve the §9.2.2.4 refusal and do not admit a scheduler
deviation.
