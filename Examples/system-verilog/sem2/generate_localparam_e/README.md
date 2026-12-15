# Generated localparam boundary receipt

This source-shaped fixture exercises a `for` generate with a per-instance
`localparam`, a parameter-sized unpacked pipeline, and a generated assignment.
The source is retained without lowering. Slang extracts it successfully.

Canonical E exposes two exact boundaries at the explicit parameter points:
`LANES=1` refuses the unresolved generated constant in the constant context,
while `LANES=2` reaches the same-event multiple-writer race and refuses it under
IEEE 1800-2023 §§4.7 and 10.4.1. Icarus Verilog 13.0 and Xcelium 24.03-s004
execute both source configurations; their rows are recorded separately from
E because E has no value result for either refusal.
