# C++ bit-field wall, 2026-12-06

The source-derived C++23 battery covers unsigned bit-field reads, signed
bit-field initialization, and bit-field writes. Clang 21.1.8 agrees at O0,
O2, and ASan+UBSan for every row. The shared front door admits the two
read/initialization rows and loudly refuses the assignment-sensitive write.

This family prices bit-field access separately from aggregate layout and
aggregate value transfer. No C++ semantic definition changed and no oracle
result beyond native agreement and the front-door verdicts is claimed.
