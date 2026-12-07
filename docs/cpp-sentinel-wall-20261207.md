# C++ `sentinel` wall, 2026-12-07

This tests-only battery covers GNU `sentinel` on variadic function declarations
with the default and explicit sentinel index. Pinned Clang 21.1.8 agrees at
O0, O2, and ASan/UBSan for both rows. The front-door result is recorded by the
harness. No C++ semantic definition changes and no C++ runner result is
claimed.
