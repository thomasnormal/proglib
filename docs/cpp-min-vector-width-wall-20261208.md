# C++ `min_vector_width` wall, 2026-12-08

This tests-only battery covers Clang's `min_vector_width` attribute at 128 and
256 bits on deterministic scalar functions. Pinned Clang 21.1.8 agrees at O0,
O2, and ASan/UBSan for both rows. The front-door result is recorded by the
harness. No C++ semantic definition changes and no C++ runner result is
claimed.
