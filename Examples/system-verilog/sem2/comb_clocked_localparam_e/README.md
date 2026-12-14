# Comb-plus-clocked localparam receipt

This source-shaped fixture combines a parameterized `always_comb` process,
an ordinary `logic` localparam, and a positive-edge `always_ff` process under
IEEE 1800-2023 §§6.20, 9.2.2.2, and 9.4.2. Canonical E retains both processes
and executes the eight-row cycle trace at `W = 4`, including unknown clock and
data values.

The receipt is differential: Icarus Verilog 13.0 and Xcelium 24.03-s004 both
produce the same rows as canonical E. The structural `lowerComb` route is a
separate admission boundary and is intentionally not used by this receipt.
