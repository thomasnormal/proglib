# Parameter-dependent runtime size-cast wall

This clean-room fixture isolates parameter-width explicit size casts in a
runtime continuous assignment under IEEE 1800-2023 §6.24.1.  Canonical E
admits the source-shaped design and retains each `AW'(expr)` node, but the
core-memory executor refuses `ConversionExpression:parameter-dependent-width`
rather than silently choosing a default width.

Icarus Verilog 13.0 and Xcelium 24.03-s004 execute the native source with the
same four rows, including unknown input bits.  Run the differential receipt
with:

```text
python3 Examples/system-verilog/sem2/param_dep_width_cast_runtime/check.py
```
