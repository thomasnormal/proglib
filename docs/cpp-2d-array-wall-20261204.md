# C++ two-dimensional array wall receipt

The source-derived battery in `harness/cpp_2d_array_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 6 | O0/O2/ASan+UBSan agree | matrix indexing, row-pointer and row-decay reads, zero initialization, and indexed write |
| REFUSE | 1 | native UB control | flat pointer crosses the inner array bound and is refused as `outOfBounds` |

The rows cover nested indexing, pointer-to-row access, row-address and row-decay
reads, flat pointer traversal, zero initialization, and a nested indexed write.
The flat-pointer row is undefined under C++23 N4950 [expr.add]/4 because its
inner three-element array is the pointer arithmetic array object, so the shared
front door reports `outOfBounds`. The row-address, row-decay, and indexed-write
controls are defined MATCH rows under [expr.ass].
