# C++ `zero_call_used_regs` wall, 2026-12-08

This tests-only battery covers GNU `zero_call_used_regs` in `used` and `all`
modes on deterministic function bodies. Pinned Clang 21.1.8 agrees at O0, O2,
and ASan/UBSan for both rows. The front-door result is recorded by the
harness. No C++ semantic definition changes and no C++ runner result is
claimed.
