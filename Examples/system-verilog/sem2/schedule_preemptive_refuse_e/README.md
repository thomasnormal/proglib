# Default-then-override scheduling differential

This source-shaped fixture exercises a blocking default followed by an
`if` override in `always_comb`, with a continuous consumer of the intermediate
signal. IEEE 1800-2023 §4.7 permits a suspension between the two blocking
writes. Canonical E2 loads the source, while the retained conservative E0
route refuses it as `Schedule:preemptive`.

The receipt runs the approved Slang extractor, checks both routes, and compares
eight rows against Icarus Verilog 13.0. The rows cover known, X, and Z values
on the selector and data operands. Xcelium 24.03-s004 is invoked through the
pinned executable and reports its own version. If no license is available, the
receipt records that no Xcelium oracle result is claimed.

```text
python3 Examples/system-verilog/sem2/schedule_preemptive_refuse_e/check.py
```
