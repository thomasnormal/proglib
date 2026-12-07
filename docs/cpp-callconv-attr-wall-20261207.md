# C++ calling-convention attribute wall, 2026-12-07

This tests-only battery covers Clang's GNU `force_align_arg_pointer` and
`no_builtin` function attributes. Pinned Clang 21.1.8 agrees at O0, O2, and
ASan/UBSan for both rows. The front-door result is recorded by the harness.
No C++ semantic definition changes and no C++ runner result is claimed.
