# Packed-struct member-index refusal

This neutral wall exercises a computed `genvar` bit select through a packed
struct member, under IEEE 1800-2023 §§7.2.1 and 11.5.1. The approved Slang
envelope retains the member-index expression; canonical E refuses the first
step with `unsupported expression 'ElementSelectExpression:member-index'`
rather than lowering it to an incorrect bit window.

Icarus Verilog 13.0 and Xcelium 24.03-s004 accept the source and agree on six
known/X/Z rows. No simulator value substitutes for the canonical refusal.
