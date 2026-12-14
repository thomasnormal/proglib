# Generate-for localparam acceptance

This clean-room source uses a legal generate-for block with a localparam
member, as permitted by IEEE 1800-2023 §27.4. The approved Slang extractor
emits the source-shaped localparam node, and the current canonical E route
admits it without lowering the construct: each generated assignment retains
its generate-local constant in the active lexical scope. Icarus Verilog 13.0
and readiness-gated Xcelium 24.03-s004 provide the same comparison rows,
including x/z inputs; those simulator values are differential evidence, not a
replacement for canonical E semantics.

Run the acceptance receipt with
`python3 Examples/system-verilog/sem2/onehot_generate_localparam_e/check.py`.
