# C1-S7 pointer-difference boundary

The C1-S7 pointer-difference slice follows C23 N3220 §6.5.7p9–10. It resolves parser-native declaration-backed VLA row extents from the declaration-time cache when computing a pointer difference. The operation still requires same-array provenance, matching bounds, an integral element distance, and a parser-native result type. Missing facts remain loud refusals.

The slice changes the pointer-subtraction arm of `evalArith`. Array indexing remains outside this boundary because it needs the separate row-subobject and array-to-pointer-decay rule review described in [the design](c1-s7-pointer-difference-design-20261208.md). The audit package for the current recut is kept outside the repository and names the exact base, candidate, patch, native rows, and build receipts.
