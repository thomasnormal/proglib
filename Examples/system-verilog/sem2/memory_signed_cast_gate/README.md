# Signed memory-cell cast gate

This clean-room source stores a signed 8-bit value in a one-rank unpacked
memory and applies the explicit 16-bit size cast to the memory cell. IEEE
1800-2023 §6.24.1 requires the signed operand to sign-extend, including the
negative values used here.

`agree.lean` checks canonical E's source-shaped memory route. `check.py`
regenerates the Slang envelope and compares the initial and three edge rows
against Icarus Verilog 13.0 and Xcelium 24.03-s004. This is an implementation
regression for `MemCycle`: the source-shaped normalizer now retains a static
memory-cell selection under the explicit cast, so the existing `signedResize`
evaluator preserves the cell's signed assignment-context extension.

The public `MemCycle` route now returns
`1111111111111111` and `1111111111111110` for the two negative values, matching
both simulators and canonical E. The initial x row remains x because the
nonblocking assignment has not committed yet.
