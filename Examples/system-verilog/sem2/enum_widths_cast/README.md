# enum_widths_cast

A package contains fixed-width `logic` enums from 2 through 8 bits. Each enum
member is explicitly cast to `int` in a localparam and XORed with an 8-bit
input. The approved-parser envelope refuses each package-enum
`ConversionExpression:Explicit` boundary under IEEE 1800-2023 §§6.19 and
6.24.1 because the admitted path disagreed on X/Z extension. The receipt
preserves known, four-unknown, and all-high-impedance simulator rows. The
four-unknown stimulus is the exact `8'hx5` used by the independent attack, not
a one-unknown 8-bit string.
