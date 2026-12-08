# S7b indexing out-of-bounds controls

These source-derived rows cover the auditor's positive and negative row and
column out-of-bounds cases for declaration-backed VLA row indexing. The four
`oob` rows must be refused when the native sanitizer reports an invalid access.
The two `defined` rows are controls that must retain their native values. The
remaining combined rows exercise containment after an outer row reaches a
one-past position. Native Clang/GCC O0/O2 and ASan+UBSan outcomes belong to the
S7b recut packet and are not inferred from source text here.
