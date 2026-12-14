# Zero-width cast refusal

This neutral source uses a parameterized sized cast whose width is the
constant zero. IEEE 1800-2023 §6.24.1 requires a positive constant width, so
the approved Slang frontend rejects the source before emitting an envelope.
Canonical E has no execution row, and both pinned simulators reject
elaboration rather than selecting a value.

Run the refusal receipt with
`python3 Examples/system-verilog/sem2/cast_w0_refuse/check.py`.
