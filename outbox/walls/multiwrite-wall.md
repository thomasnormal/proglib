# Same-event multiple-write scheduling wall

Date: 2026-12-20

The neutral source `multiwrite.sv` has two ordinary edge-sensitive processes
writing the same output on the same clock event.

```systemverilog
module multiwrite(input logic clk, input logic a, output logic y);
  always @(posedge clk) y = a;
  always @(posedge clk) y = ~a;
endmodule
```

The approved Slang extractor accepts the source, and `load_design_sv2` builds
the source-shaped `Design`.  The ordinary refusal census reports this exact
canonical-E boundary:

```
Event:multiple-write: 4.7/10.4.1: same-event processes write the same variable; the standard leaves the update order open and canonical E refuses the race
```

The canonical-E runner reaches the same refusal while instantiating the
execution design:

```
ERROR: instantiateE2: Event:multiple-write: 4.7/10.4.1: same-event processes write the same variable; the standard leaves the update order open and canonical E refuses the race
```

IEEE 1800-2023 §§4.7 and 10.4.1 leave the ordering of same-event active
updates open.  The source is legal, but a deterministic admitted value would
silently choose one permitted ordering.  The ordinary route therefore refuses
until its schedule semantics proves every allowed resolution or exposes an
explicit obligation.

The source was compiled and run with both pinned simulators using rows for
`a=0`, `a=1`, `a=x`, and `a=z`.  The tools reported their own versions.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) produced:

```
a=0 y=0
a=1 y=0
a=x y=x
a=z y=x
```

Xcelium 24.03-s004 produced:

```
a=0 y=1
a=1 y=0
a=x y=x
a=z y=x
```

The differing known-value rows are the expected witness that the result
depends on the unresolved active-event ordering.  No canonical-E result is
claimed because admission stops at the named wall.
