# C++ two-dimensional array wall receipt

The source-derived battery in `harness/cpp_2d_array_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 4 | O0/O2/ASan+UBSan agree | matrix indexing and pointer reads |
| REFUSE | 1 | O0/O2/ASan+UBSan agree | matrix indexed write |

The rows cover nested indexing, pointer-to-row access, flat pointer traversal,
zero initialization, and a nested indexed write. No C++ semantic definition
changed.
