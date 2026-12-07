# C++ extra sanitizer attribute wall, 2026-12-07

This tests-only battery covers Clang's GNU `no_sanitize("kernel-address")` and
`no_sanitize("safe-stack")` function attributes. Pinned Clang 21.1.8 accepts
both rows, and O0, O2, and ASan/UBSan produce the same result. The front-door
result is recorded by the harness. No C++ semantic definition changes and no
C++ runner result is claimed.
