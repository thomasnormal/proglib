# Package-array constant-function evaluation

This neutral source places a package packed-struct array lookup inside a
constant function called by a `localparam`, under IEEE 1800-2023 §§11.2.1 and
13.4.3. The approved Slang envelope retains the source-shaped lookup as a
`PackageAggElem` under the explicit 32-bit `Resize`; canonical E evaluates the
constant function without lowering the source-shaped access.

The source's intended value is `P_OK = 1`, so canonical E and Xcelium
24.03-s004 provide the same five rows, mirroring `i_a` including x/z input
bits. Icarus Verilog 13.0 does not implement this packed-struct package
lookup, so no Icarus oracle result is claimed. The aggregate metadata
preserves the packed array range `[1:0]`, its packed `val` field, and one
default row per concatenated element (IEEE 1800-2023 §§7.2.1 and 10.9.2).
