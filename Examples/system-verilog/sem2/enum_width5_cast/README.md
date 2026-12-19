# enum_width5_cast

A five-bit package enum member is explicitly cast to `int` in a localparam and
used in an eight-bit-to-32-bit XOR.  The approved-parser envelope refuses the
package-enum `ConversionExpression:Explicit` boundary under IEEE 1800-2023
§§6.19 and 6.24.1 because the admitted path disagreed on X/Z extension.  The
receipt preserves known, four-unknown, and four-high-impedance simulator rows.
The `xxxx0101` and `zzzz0101` rows are the width-correct recut of the rejected
audit probe `x0000101`.
