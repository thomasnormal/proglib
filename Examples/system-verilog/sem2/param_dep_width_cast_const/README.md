# Parameter-dependent constant size-cast wall

This clean-room fixture isolates a parameter-width explicit size cast in a
`localparam`, as specified by IEEE 1800-2023 §§6.24.1 and 11.2.1.  The
approved Slang envelope retains the `W'(1)` expression.  Canonical E refuses
the unresolved parameter-dependent width with
`ConversionExpression:parameter-dependent-width` instead of evaluating a
default-width approximation.

Icarus Verilog 13.0 and Xcelium 24.03-s004 both execute the source for two
parameter instantiations.  The checker covers zero, one, wraparound, and x/z
inputs:

```text
python3 Examples/system-verilog/sem2/param_dep_width_cast_const/check.py
```
