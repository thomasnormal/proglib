# C++ designated-initializer wall, 2026-12-06

The source-derived C++23 battery covers ordered, reordered, and nested
designated initialization of aggregate objects. Clang 21.1.8 agrees at O0,
O2, and ASan+UBSan for every row. The shared front door returns the same
integer result for each row.

This family prices designated initialization separately from aggregate
layout and aggregate value transfer. No C++ semantic definition changed and
no oracle result beyond native agreement and the front-door model result is
claimed.
