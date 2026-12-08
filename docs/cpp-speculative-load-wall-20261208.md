# C++ `speculative_load_hardening` wall, 2026-12-08

This tests-only battery covers Clang's `speculative_load_hardening` function
attribute on a direct return and an integer-argument call. Pinned Clang 21.1.8
agrees at O0, O2, and ASan/UBSan for both rows. The front-door result is
recorded by the harness. No C++ semantic definition changes and no C++ runner
result is claimed.
