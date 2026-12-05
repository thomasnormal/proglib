# Automatic local in `always @*`

IEEE 1800-2023 §§9.2.2.2 and 10.4 define the implicit-event process and its
activation-local automatic storage. The ordinary canonical-E route retains the
`LocalDecl` node, allocates a fresh local frame for each activation, and matches
all eight clean-room rows against Xcelium 24.03-s004. Icarus Verilog 13.0
rejects the unchanged source because it does not support the explicit lifetime
syntax.
