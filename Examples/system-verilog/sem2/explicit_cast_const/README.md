# explicit_cast_const

A package-scoped 3-bit enum member is explicitly cast to `int` in a typed
`localparam`, then used as the width of a sized cast.  The approved parser now
keeps this package-enum conversion as a loud refusal because the former
admission produced a wrong four-state value for a width-5 x-valued enum
variant.  The fixture preserves simulator rows against Icarus and the
canonical Lean refusal under IEEE 1800-2023 §§6.19, 6.24.1 and 11.2.1.
