# Canonical E nested generated array

This source-shaped receipt exercises a nested generated-array packed select under IEEE 1800-2023 §§7.4.6 and 11.5.1. The envelope is regenerated through the approved Slang extractor. Canonical E refuses the `W=4` instance with `Resize:target-narrower-than-expression` and executes the `W=8` instance with eight rows matching the source semantics. Icarus Verilog 13.0 and Xcelium 24.03-s004 each match all sixteen source rows across both widths, including known, x, and z inputs.
