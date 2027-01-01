# Packed arrays of enums

IEEE 1800-2023 §§6.18, 6.19 and 7.4.1 make each element as wide as the
declared enum base. Fixed enumerator values do not fix that width.
At N=3 the pair in packed_enum_width.sv has six bits. Reducing the input
100000 must yield 1. Sampling the default four-bit layout would lose the
high bit and return 0.

The extractor refuses the varying declaration at both points with
`VariableSymbol:type` until the element width is represented throughout
the selection and conversion paths. A block-local pair has the same
layout. Both ordinary and retained extraction refuse that declaration
with `VariableDeclStatement:type` because the local evaluator reads the
width at the default point. In packed_enum_count.sv the package fixes
the element width at two bits while the module parameter changes the
number of elements. Both points must refuse here too.

In packed_enum_fixed.sv the package
owns the width. The module parameter can change the input width, while
the pair stays four bits wide.

From the repository root, build LeanModels.Sv.Ingest2 and
LeanModels.Sv.Kernel.CoreMemExec with Lake. Run
`python3 Examples/system-verilog/sem2/packed_enum_width/check.py`.
The checker compares Icarus and Xcelium and checks canonical E's refusal
and fixed-width outputs. Set SV_XRUN to a simulator wrapper if needed.
