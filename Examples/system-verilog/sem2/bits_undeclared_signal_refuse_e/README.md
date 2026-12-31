# `$bits` on a declared signal

This neutral source exercises a `$bits` call on the declared packed input `a`
in a `localparam` initializer. IEEE 1800-2023 §20.6 defines `$bits` as a
constant expression that returns the bit length of its argument. The current
canonical-E route retains the source-shaped query and uses the declaration's
width, so the design loads with `W = 8`.
