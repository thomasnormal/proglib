# Signed function memory index rows

This clean-room source checks paired automatic functions whose signed and
unsigned two-bit inputs index a four-cell unpacked memory. Signed negative rows
are out of range and produce four-state `xxxx`, while the same bits reach cells
2 and 3 through the unsigned formal. The Lean rows exercise both source-shaped
memory functions and retained procedural bodies. The checker compares
SystemVerilog against Icarus and Xcelium.
