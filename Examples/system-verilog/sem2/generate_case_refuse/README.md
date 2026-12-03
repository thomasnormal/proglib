# Case-generate containment receipt

The parser marks the unselected arms of the source-shaped case-generate as
`CaseGenerate:unsupported` instead of flattening them into unconditional
assignments. This is the loud boundary for IEEE 1800-2023 §27.5 while the
selector and arm list still lack a direct semantic case. The receipt includes
x/z operand rows from Icarus Verilog 13.0 and Xcelium 24.03-s004.
