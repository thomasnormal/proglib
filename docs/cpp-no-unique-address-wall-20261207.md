# C++ `no_unique_address` wall, 2026-12-07

This tests-only battery covers empty and non-empty members carrying the C++20
`[[no_unique_address]]` attribute. Pinned Clang 21.1.8 agrees at O0, O2, and
ASan/UBSan for both rows. The front-door result is recorded by the harness.
No C++ semantic definition changes and no C++ runner result is claimed.
