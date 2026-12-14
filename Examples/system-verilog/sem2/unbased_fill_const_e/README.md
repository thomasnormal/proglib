# Unbased-unsized literal in a constant comparison

This clean-room source exercises the context-directed `'0` operand in a
constant comparison inside a localparam concatenation. The ordinary route
keeps the comparison at the four-bit parameter width, so the default `LIM`
produces a two-bit zero mask. The receipt covers the default and an override
where `LIM == '0` is true, with rows checked against both pinned simulators.
