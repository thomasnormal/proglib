# Package-array struct read in a constant function

This source exercises IEEE 1800-2023 §§11.2.1, 13.4.3, and 7.2. Canonical E
retains the package array, packed struct member select, and automatic
constant-function loop, then refuses the constant-context read rather than
approximating it. The exact refusal is
`localparam 'P_OK': constant function 'all_aligned': signal 'P_TBL' in a constant context`.

Icarus Verilog 13.0 rejects this package-array member syntax (and aborts in its
front end), so no Icarus oracle result is claimed. Xcelium 24.03-s004 accepts
the source and produces matching rows for 0, 1, x, and z inputs.
