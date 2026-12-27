# C++ `alias` wall, 2026-12-07

This tests-only battery covers GNU `alias` on two C-linkage function aliases.
Pinned Clang 21.1.8 agrees at O0, O2, and ASan/UBSan for both rows. The
front door gives a loud parser-native refusal for the unsupported C++ linkage
declaration on each row. No C++ semantic definition changes and no C++ runner
result is claimed.
