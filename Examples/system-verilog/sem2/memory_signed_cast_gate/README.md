# Signed memory-cell cast gate

This clean-room source stores a signed 8-bit value in a one-rank unpacked
memory and applies the explicit 16-bit size cast to the memory cell. IEEE
1800-2023 §6.24.1 requires the signed operand to sign-extend, including the
negative values used here.

`agree.lean` checks canonical E's source-shaped memory route. `check.py`
regenerates the Slang envelope and compares the initial and three edge rows
against Icarus Verilog 13.0 and Xcelium 24.03-s004. This is an implementation
gate for `MemCycle`: its current size-cast branch uses `resizeU` unconditionally,
so an all-signed old-equals-new theorem would be false until that route either
preserves signedness or refuses the signed case explicitly.

The current public MemCycle route is recorded separately in `agree.lean`. It
returns `0000000011111111` and `0000000011111110` for the two negative values,
where both simulators return `1111111111111111` and `1111111111111110`. The
unconditional branch was introduced by landed commit `27c44bd85`. This is an
existing wrong answer, listed as an intended R21 correction rather than hidden
by the canonical-E result.
