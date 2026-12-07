# C++ instrumentation wall, 2026-12-07

This tests-only battery covers Clang's GNU `patchable_function_entry` and
`no_reorder` function attributes. Pinned Clang 21.1.8 accepts both rows, with
`no_reorder` producing its expected ignored-attribute warning, and O0, O2, and
ASan/UBSan produce the same result. The front-door result is recorded by the
harness. No C++ semantic definition changes and no C++ runner result is
claimed.
