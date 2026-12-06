# Issue 12 R18 parameter-derived size cast

This clean-room receipt keeps the reporter's source unchanged. The cast width
is a localparam derived from the module parameter, `W = $clog2(N+1)`, and is
bound per elaborated instance. Canonical E admits `N=5` and `N=7`, producing
`101` and `111`. The source-shaped operation follows IEEE 1800-2023 §§6.24
and 11.8.2. The differential check compares both rows with Icarus Verilog
13.0 and Xcelium 24.03-s004.
