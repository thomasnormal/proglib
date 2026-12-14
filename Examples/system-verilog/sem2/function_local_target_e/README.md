# Scalar function-local target receipt

This source-shaped fixture exercises an automatic function with a scalar local
variable assigned twice before the function result is copied to the module
output under IEEE 1800-2023 §10.4. Canonical E executes the initial call and
produces `y = 1`; Icarus Verilog 13.0 and Xcelium 24.03-s004 agree.

The receipt is intentionally separate from array-local refusal cases: it keeps
the scalar local target and function call nodes intact rather than lowering or
approximating them.
