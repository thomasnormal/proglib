# Hierarchical child memories

This clean-room fixture checks that a child module's unpacked memory remains
source-shaped when hierarchy is merged. Each direct instance receives its own
`CoreMemDecl` and its own `MemState.ofShapes` cells, initialized to `x`; writes
to one instance do not change the other. Two more child instances are created
inside a counted generate loop, exercising the same memory construction there.

The fixture follows IEEE 1800-2023 §§7.4.5 (unpacked arrays), 9.4.2 (clocked
procedural assignments), 23.3.3 (port connections), and 27.4 (generate
constructs). `check.py` regenerates the envelope, compares the four rows with
Icarus, and runs the canonical `instantiateE2H`/`runCoreMemRows` path.
