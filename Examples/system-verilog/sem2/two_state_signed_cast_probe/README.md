# Signed 4-state to 2-state explicit casts

This fixture covers the signed and unsigned source sides of an explicit size
cast to each 2-state integral target: `byte`, `shortint`, `int`, and
`longint`.  The committed probe has the four required stimuli (`0`, all ones,
all `x`, and all `z`); `check.py` expands that same matrix to 40 designs
(source widths 1, 4, 8, 16, and 32, with both source signednesses) and runs
all four stimuli through canonical E, Icarus Verilog, and Xcelium when the
latter is available.

IEEE 1800-2017 §6.24.1 defines the explicit cast.  §6.11.2 requires a
4-state value converted to a 2-state type to convert unknown and high-impedance
bits to zero.  Therefore the `x` and `z` rows must be all zero at the target
width, including when the source is signed; returning `x` or `z` is a wrong
value, not a permitted approximation.

The extractor and E lowering preserve the explicit cast node and apply the
same `Squash2` conversion on both signed and unsigned source paths.  Until
that path is correct, a signed 4-state-to-2-state cast must refuse loudly
rather than admit a wrong value.

Run the differential battery with:

```text
python3 Examples/system-verilog/sem2/two_state_signed_cast_probe/check.py
```
