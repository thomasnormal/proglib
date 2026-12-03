# Automatic function call in a clocked procedural expression

This clean-room source preserves the handoff shape of a 32-bit automatic
bit-reversal function with a parser-shaped loop, called on the right-hand side
of a clocked nonblocking assignment. Canonical E binds the 32-bit formal by
value, executes the retained loop, and applies the destination width at the
assignment. The receipt covers the default 32-bit destination, an 8-bit
destination, and x-valued arguments under IEEE 1800-2023 §§11.4.3, 12.7.1,
13.4, and 13.5.
