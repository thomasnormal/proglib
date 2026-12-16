# Conditional parameter-dependent constant size cast

This clean-room fixture exercises a sized cast whose width is an elaboration-time
constant expression, not a bare parameter: `PW = (D > 1) ? $clog2(D) : 1`
and `LAST = PW'(D - 1)`.  The source-shaped cast is retained and evaluated at
each parameter binding under IEEE 1800-2023 §§6.24.1 and 11.2.1; no default
width is substituted.

The receipt covers `D = 1, 2, 3, 4, 8, 16`, including x/z input bits.  The
approved extractor, canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004
must agree on every row:

```text
python3 Examples/system-verilog/sem2/param_dep_width_cond_const/check.py
```
