# Unbased-unsized literal in a constant context

This clean-room source uses the parser-shaped package function call from a
localparam initializer. Its `'0` result is a legal unbased-unsized literal
under IEEE 1800-2023 §§5.7.1 and 6.20. The ordinary route evaluates the
function and retains the four-bit result. The source receipt records the
defined simulator value.
