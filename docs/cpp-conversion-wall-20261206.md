# C++ conversion-function wall, 2026-12-06

The source-derived C++23 battery covers implicit integer conversion, explicit
boolean conversion, and pointer conversion operators. Clang 21.1.8 agrees at
O0, O2, and ASan+UBSan for every row. The shared front door loudly refuses
each row at its static or functional cast boundary.

This family prices conversion-function handling separately from overloaded
operators, constructors, and casts. No C++ semantic definition changed and no
oracle result beyond native agreement and the loud front-door refusals is
claimed.
