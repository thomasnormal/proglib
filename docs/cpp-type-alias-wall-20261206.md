# C++ type-alias wall, 2026-12-06

This tests-only battery runs four unchanged C++23 sources through the shared
front door. The `typedef` alias is admitted and matches the pinned Clang
21.1.8 oracle. A `using` alias, `decltype` declaration and placeholder `auto`
declaration remain loud model refusals because their parser-native declaration
or type evidence is not converted. No C++ semantic definition changes and no
C++ runner result is claimed.

| row | construct | front-door result | native result |
| --- | --- | --- | --- |
| `using-alias` | `using U = unsigned` object | loud REFUSE, `TypeAliasDecl` not converted | exit 0 at O0/O2/ASan+UBSan |
| `typedef-alias` | `typedef unsigned U` object | MATCH | exit 0 at O0/O2/ASan+UBSan |
| `decltype-alias` | `decltype(x)` object | loud REFUSE, missing parser-native `QualType` | exit 0 at O0/O2/ASan+UBSan |
| `auto-deduced` | placeholder `auto` object | loud REFUSE, missing parser-native `QualType` | exit 0 at O0/O2/ASan+UBSan |

The source bodies are embedded in `harness/cpp_type_alias_wall_test.py`, and
the test uses the pinned Clang C++23 profile and the repository's `tools/leanc`
front door. A refusal is recorded as a wall, never as a match.
