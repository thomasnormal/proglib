# Ibex primitive dependency receipt

This clean-room source-shaped fixture isolates a scalar built-in `and` gate
inside the primitive dependency family reached by the pinned Ibex closure.
The primitive output remains a variable port, and the wrapper module retains
ordinary source-shaped port connections under IEEE 1800-2023 §28.

The canonical-E receipt covers 0, 1, x, and z on both operands. Xcelium
24.03-s004 executes the unchanged source and matches all seven rows. Icarus
Verilog 13.0 rejects the same legal source because its elaborator does not
allow a primitive to drive a variable output. The check records that source
refusal explicitly instead of selecting an Icarus value.

Run `TMPDIR=<scratch> python3 Examples/system-verilog/sem2/ibex_primitive_e/check.py`.
The full Ibex dependency closure remains outside ordinary admission, so this
receipt records the isolated primitive family only.
