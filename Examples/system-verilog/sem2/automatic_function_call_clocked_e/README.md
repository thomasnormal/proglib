# Automatic function call in a clocked procedural expression

This clean-room source preserves the handoff shape of a 32-bit automatic
bit-reversal function with a parser-shaped loop, called on the right-hand side
of a clocked nonblocking assignment. Canonical E binds the 32-bit formal by
value and executes the retained loop at the default width. The W=8
specialization reaches the exact loud refusal
`Resize:target-narrower-than-expression`. The receipt covers both widths and
x-valued arguments under IEEE 1800-2023 §§11.4.3, 12.7.1, 13.4, and 13.5.
The W=8 rows printed by Icarus Verilog 13.0 and Xcelium 24.03-s004 are
simulator-only source rows because the ordinary route refuses that instance.
