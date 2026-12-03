# Self-check aggregate-member containment receipt

The self-check evaluator refuses a missing flattened aggregate leaf instead of
splitting the name and returning the packed parent. This preserves the
parser-provided aggregate path under IEEE 1800-2023 §7.2.1. Icarus Verilog
13.0 refuses unpacked structs in this source, while Xcelium 24.03-s004 prints
`x=3 y=c g=7`, so no two-simulator value match is claimed.
