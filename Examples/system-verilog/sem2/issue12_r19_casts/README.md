# Issue 12 R19 elaboration-time size casts

This fixture contains the 15 previously refused neighbours of the reporter's
parameter-derived size cast. The source remains parser-shaped and each width is
bound at the elaboration point under IEEE 1800-2023 §§6.24.1 and 11.8.2.

The rows are `unsigned_param_narrow`, `typedef_param_cast` at `N=5` and
`N=255`, the five arithmetic operands (`/`, `%`, `**`, `>>`, `>>>`),
`nested_cast` at the default and `W=8`, `package_cast`, `count_eq_cast`, and
`enum_param_cast`, `enum_unsized_cast`, and `enum_fixed_cast`. The approved
pyslang extractor regenerates every checked-in envelope byte-for-byte.

Canonical E matches the pinned Icarus Verilog 13.0 and Xcelium 24.03-s004
receipts for all 15 rows. The three enum rows retain the simulator's Icarus
elaboration assertion as a simulator diagnostic where applicable, while
Xcelium agrees with E. No row produces a wrong value or the internal
`function '<size cast>' is not declared` refusal.

The E output values are `5`, `5`, `255`, `12`, `1`, `9`, `13`, `13`, `5`,
`181`, `5`, `1`, `4`, `4`, and `5`, in the row order above. The two nested
cast values are shown at the 16-bit output width as `0005` and `00b5`.
