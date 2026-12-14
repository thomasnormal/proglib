# Unbased fill constant refusal

This neutral wall exercises an unbased-unsized literal (`'0`) inside a
comparison within a `localparam` concatenation, under IEEE 1800-2023 §§5.7.1
and 11.2.1. The approved Slang envelope retains the literal and canonical E
refuses during defaults elaboration with the exact `no context width` status,
rather than guessing a width for the constant expression.

Icarus Verilog 13.0 and Xcelium 24.03-s004 accept the source and agree on six
known/X/Z rows for the default parameter value. No canonical execution row is
claimed after loader refusal.
