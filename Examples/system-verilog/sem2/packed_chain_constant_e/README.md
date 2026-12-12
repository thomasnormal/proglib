# Packed member chain in initial state

A packed struct contains a two-dimensional packed array. An initial assignment
sets the struct to zero before reading `r.data[1][2]`. The ordinary E route
uses `initialState` and returns `0`, matching Icarus Verilog 13.0 and Xcelium
24.03-s004.
