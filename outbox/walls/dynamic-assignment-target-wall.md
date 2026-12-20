# Dynamic packed part-select assignment target wall

Date: 2026-12-20

The neutral clean-room source `clean_assignment_target.sv` declares an 8-bit
temporary and assigns a run-time indexed part-select in an `always_comb`
process.

```systemverilog
module clean_assignment_target(input logic [7:0] a, input logic [2:0] i,
                               output logic [7:0] y);
  logic [7:0] r;
  always_comb begin
    r = '0;
    r[i +: 4] = a[i +: 4];
  end
  assign y = r;
endmodule
```

The approved Slang extractor accepts the source.  The ordinary
`load_design_sv2` route refuses before canonical instantiation with this exact
message:

```
AssignmentExpression:target: IEEE 1800-2023 §§11.5.1 and 10.3: dynamic unpacked-array assignment target is outside canonical E's memory-target evaluator
```

This is a loader/admission wall for a source-shaped indexed assignment target.
IEEE 1800-2023 §11.5.1 governs indexed part-select targets and §10.3 governs
procedural assignment statements.  The route must retain the refusal until the
target evaluator handles this construct without dropping the dynamic range.

The source rows were run with Icarus Verilog 13.0 and Xcelium 24.03-s004.
Both simulators produced the same rows:

```
a=10100101 i=000 y=00000101
a=10100101 i=100 y=10100000
a=00111100 i=111 y=00000000
a=xxxxxxxx i=001 y=000xxxx0
a=zzzzzzzz i=010 y=00zzzz00
a=10100101 i=x01 y=00000000
a=10100101 i=z10 y=00000000
```

No canonical-E output is claimed because admission stops at the named wall.
