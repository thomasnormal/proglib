# C++ two-dimensional array wall receipt

The source-derived battery in `harness/cpp_2d_array_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 5 | O0/O2/ASan+UBSan agree | matrix indexing, pointer reads, and indexed write |
| REFUSE | 0 | — | — |

The rows cover nested indexing, pointer-to-row access, flat pointer traversal,
zero initialization, and a nested indexed write. The indexed-write expectation
was stale: C++23 N4950 [expr.ass] defines the assignment, and the shared
front door now returns the native zero result for that row.
