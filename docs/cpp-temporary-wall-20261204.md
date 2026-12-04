# C++ temporary-materialization wall receipt

The source-derived battery in `harness/cpp_temporary_wall_test.py` was
replayed against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 0 | O0/O2/ASan+UBSan agree | none |
| REFUSE | 4 | O0/O2/ASan+UBSan agree | cast and reference boundaries |

The rows cover temporary aggregate member access, a temporary bound to a const
reference, aggregate copy initialization, and a conditional temporary. No C++
semantic definition changed.
