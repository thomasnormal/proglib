# C++ constexpr and sizeof wall receipt

The source-derived battery in `harness/cpp_constexpr_sizeof_test.py` was
replayed against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 0 | O0/O2/ASan+UBSan agree | none |
| REFUSE | 2 | O0/O2/ASan+UBSan agree | type-trait and constexpr-member boundaries |

The rows cover a typedef `sizeof` query and a static constexpr data member. No
C++ semantic definition changed.
