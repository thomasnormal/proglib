# Ibex packed-struct port boundary receipt

This clean-room source-shaped fixture isolates the packed four-state struct
port family reached by the pinned Ibex closure. The input port is a parser-native
packed struct, and the `always_comb` body reads one member under IEEE
1800-2023 §§6.24 and 9.2.2.2. It preserves the aggregate port node instead of
flattening it.

The canonical-E receipt covers known, mixed, and unknown 4-state values. The
paired check regenerates the envelope and compares the same four rows with
Icarus Verilog 13.0 and Xcelium 24.03-s004.

Run `TMPDIR=<scratch> python3 Examples/system-verilog/sem2/ibex_struct_port_e/check.py`.
The full Ibex dependency closure remains outside ordinary admission, so this
receipt records the isolated wall family only.
