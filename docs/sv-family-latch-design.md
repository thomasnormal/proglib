# Level-sensitive latch processes and gated clocks

This note defines the boundary for a source-shaped `always_latch` process and
the gated-clock use that depends on it. It follows IEEE 1800-2023 §§9.2.2.3,
9.2.2.3.1, 9.2.2.4, and 9.4.2. The process remains an `AlwaysLatch` parser
node. The loader must not lower it to an `always_comb` or an edge-triggered
process before the semantics sees the node.

## Level-sensitive state

An `always_latch` process has an implicit sensitivity set derived from the
variables read by its body. A wake-up evaluates the retained statement list in
the enclosing four-state semantics. When the latch condition is true, the
assigned storage takes the evaluated right-hand side. When the condition is
false, the storage keeps its previous value. The state therefore survives
between wake-ups and between clock cycles. A declaration with no assignment on
some path is a hold path, not an uninitialised default.

The condition and data retain all four-state values. An unknown or high-
impedance condition must follow the existing relational decision semantics,
including every permitted 0/1 resolution. The evaluator cannot select an
x-optimistic simulator branch. A read of the held storage observes the same
state object that a later wake-up updates. Multiple latch outputs retain
independent state unless the source connects them through an explicit net or
assignment node.

The canonical E state needs one retained value per latch target, a wake-up
relation for the process's implicit sensitivity, and an event ordering rule for
writes that become visible to other processes. A process containing a timing
control, an unsupported target, or an unresolved decision remains a named
refusal. The scalar cycle profile must refuse this node until it has a theorem
relating its cycle boundary to the level-sensitive state relation.

## Gated-clock composition

A standard clock-gating cell uses the latch output as the control for a gated
clock. The latch is transparent while its gate input permits capture and holds
the control value before the source clock edge. A downstream `always_ff`
process then responds to the gated clock edge under §9.2.2.4 and §9.4.2. The
ordinary route must keep the latch process, the clock expression, and the
edge process as separate AST nodes. It must preserve the ordering that makes a
latched gate stable for the edge and must retain the possibility of a
simultaneous or unknown event where the standard leaves it open.

The composed state consists of the latch value, the gated-clock event source,
and the edge process state. A proof of a gated-clock block supplies an
invariant connecting the latch output to the clock event source. It may claim
that a disabled gate produces no downstream edge only after proving that
invariant for every permitted input and event resolution. It cannot replace
the latch by a Boolean clock-enable assumption.

## Differential rows

The clean-room fixture `wall_latch.sv` is the minimal refusal row. Before
admission, the differential fixture must add source-shaped rows for gate and
data values 0, 1, x, and z, the first activation, a false-condition hold, and
an update after a held value. A companion gated-clock fixture must exercise a
latched gate followed by an `always_ff` process for enabled, disabled,
simultaneous, and x/z control rows. Every value row is run against Icarus
Verilog 13.0 and Xcelium Verilog 24.03-s004. A row is recorded as a named
refusal when either route is outside its declared tier. No simulator result is
claimed until both pinned runs have produced it.

## Wall ranking

This family ranks immediately after the scheduler and event-control walls and
before hierarchy or edge-child work. A gated-clock design cannot reach a
faithful downstream `always_ff` result while its level-sensitive gate is
refused. The first implementation should therefore establish retained latch
state and its event ordering, then connect that state to the existing edge
process semantics. It must not widen the scalar cycle profile by silently
sampling the latch once per cycle.

## Conservativity

For every design whose process set contains no `AlwaysLatch` node, adding the
latch case leaves the existing canonical E state, step, and observations
unchanged. For a latch-shaped design that is outside the admitted fragment,
the loader continues to return the named `AlwaysLatch` refusal. The
conservativity statement does not assert a value for a gated clock until the
latch/event ordering relation has been proved.

## Current-head receipt

On 2026-12-05 at public head `60a497529`, the minimal `always_latch_e.sv`
fixture is admitted by the ordinary route. Icarus Verilog 13.0 and Xcelium
24.03-s004 agree on six rows covering the initial unknown value, false-gate
hold, enabled capture, an enabled update, and a held value followed by another
capture. The rows are `x, x, 1, 0, 0, 1` for `q`. This current result
supersedes the older refusal-only ranking text. The broader gated-clock
composition remains outside the scalar cycle profile until its retained-state
ordering relation is proved.
