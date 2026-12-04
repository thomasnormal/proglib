# C++ array and pointer-access wall receipt

The source-derived battery in `harness/cpp_array_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 4 | O0/O2/ASan+UBSan agree | array and pointer reads |
| REFUSE | 1 | O0/O2/ASan+UBSan agree | array-index write refusal |

The rows cover array indexing, pointer indexing, pointer arithmetic, and an
array-pointer round trip. No C++ semantic definition changed.
