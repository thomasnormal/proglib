# C++ attribute wall, 2026-12-07

This tests-only battery runs two unchanged C++23 attribute forms through the
shared front door. The rows cover `[[fallthrough]]` in a switch and
`[[maybe_unused]]` on a local. Clang 21.1.8 returns zero at O0, O2, and
ASan/UBSan for both rows. The front-door verdicts are recorded by the harness.
No C++ semantic definition changes and no C++ runner result is claimed.
