# enum_width5_cast

A five-bit package enum member is explicitly cast to `int` in a localparam and
used in an eight-bit-to-32-bit XOR.  The receipt covers known, four-unknown,
and four-high-impedance inputs.  The `xxxx0101` and `zzzz0101` rows are the
width-correct recut of the rejected audit probe `x0000101`.
