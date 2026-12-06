# Loop-bound-width containment

This clean-room battery covers eight procedural-loop guards whose operands are
not entirely 32-bit signed `int` expressions: narrow division, remainder,
addition, multiplication, an untyped parameter plus a sized literal, two
8-bit bounds, and the same narrow division in a final branch. IEEE 1800-2023
§§11.6.1 and 11.8.1/11.8.2 size each comparison at its common type; the old
own-width worker is therefore not sound for these shapes.

At each `MODE` point canonical elaboration retains the loop and sets
`exactLoops`; the canonical initial/combinational route refuses loudly instead
of answering with the old worker. `agree.lean` checks all eight refusals.
`check.py` compares the corresponding simulator values on Icarus Verilog 13.0
and Xcelium 24.03-s004. This receipt does not claim S1 v4 or the full SV push
gate. The independent LOOP-L2 S1 v3 audit covered 67 attack rows and counted
54 procedural loop headers in the repository; this battery is the committed
eight-row containment subset of that audit.
