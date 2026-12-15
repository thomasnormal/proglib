# Runtime fixed-localparam size cast

This clean-room fixture exercises the fixed-size cast form `W'(expr)` in a
runtime continuous assignment (IEEE 1800-2023 §6.24.1).  Slang's envelope keeps
the cast source-shaped, and canonical E admits the design and its cross-checks.
The CoreMem runtime retains the parser-native call boundary and refuses it with
`CallExpression:user-function: function '<size cast>' is not declared` rather
than silently treating the cast as an ordinary arithmetic operation.

The simulator rows cover ordinary addition, 16-bit wraparound, a nontrivial
offset, and x/z operands.  Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on
all six rows; no E output row is claimed because the canonical runtime refusal
is the expected result.

Run the focused receipt and differential comparison with:

```text
lake env lean Examples/system-verilog/sem2/size_cast_fn_runtime/agree.lean
python3 Examples/system-verilog/sem2/size_cast_fn_runtime/check.py
```
