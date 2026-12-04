# Canonical-E case in an edge memory process

This clean-room fixture keeps a one-rank unpacked memory and a parser-native `case` inside an `always_ff` edge body under IEEE 1800-2023 §§10.4.2 and 12.5. The approved Slang extractor currently refuses the source because its initial writes to `mem[0]` and `mem[1]` conflict with the `always_ff` process. The checker pins both exact refusal messages in Lean and records six source rows from Icarus Verilog 13.0 and Xcelium 24.03-s004. No canonical-E value result is claimed.
