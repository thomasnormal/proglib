# C++ security attribute wall, 2026-12-07

This tests-only battery covers Clang's GNU `no_sanitize_coverage` and
`nocf_check` function attributes. Pinned Clang 21.1.8 accepts both rows with
only the expected target-feature or unsupported-attribute warnings, and O0,
O2, and ASan/UBSan produce the same result. The front-door result is recorded
by the harness. No C++ semantic definition changes and no C++ runner result is
claimed.
