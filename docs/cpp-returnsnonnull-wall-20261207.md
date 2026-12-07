# C++ GNU `returns_nonnull` wall, 2026-12-07

This tests-only battery covers Clang's GNU `returns_nonnull` function attribute
on a pointer-returning function and a member function. Pinned Clang 21.1.8
agrees at O0, O2, and ASan/UBSan for both rows. The front-door result is
recorded by the harness. No C++ semantic definition changes and no C++ runner
result is claimed.
