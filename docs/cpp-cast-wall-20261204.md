# C++ cast wall receipt

The source-derived battery in `harness/cpp_cast_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 0 | O0/O2/ASan+UBSan agree | none |
| REFUSE | 5 | O0/O2/ASan+UBSan agree | loud cast refusals |

The rows cover numeric static and functional casts, pointer static and
reinterpret casts, and const casts. No C++ semantic definition changed.
