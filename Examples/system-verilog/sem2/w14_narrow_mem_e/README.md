# Parameterised narrow memory wall

This neutral source-shaped fixture exercises a parameterised unpacked memory
under IEEE 1800-2023 §§7.4.2 and 23.10. The default element width is 8 bits.
Canonical E admits the default `[P_W=8, P_D=4]` instance and its five-row
memory run (`00000001`, `00000001`, `00000001`, `00000011`, `00000011`). The
same source instantiated at `[P_W=1, P_D=4]` and
`[P_W=3, P_D=4]` currently refuses with
`Resize:target-narrower-than-expression`. The refusal is loud because the
retained default-width expression is wider than the overridden target.

The Icarus Verilog 13.0 and Xcelium 24.03-s004 testbenches cover known data and
x and z data values with known control and address, and match the admitted
default-width rows. The
narrow instances execute in both simulators and are the pending admission wall.
