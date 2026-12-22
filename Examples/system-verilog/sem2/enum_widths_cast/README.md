# enum_widths_cast

A package contains fixed-width `logic` enums from 2 through 8 bits. Each enum
member is explicitly cast to `int` in a localparam and XORed with an 8-bit
input. The receipt covers known, four-unknown, and all-high-impedance inputs;
the four-unknown stimulus is the exact `8'hx5` used by the independent attack,
not a one-unknown 8-bit string.
