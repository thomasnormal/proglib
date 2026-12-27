# C++ cast wall receipt

The source-derived battery in `harness/cpp_cast_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 2 | O0/O2/ASan+UBSan agree | numeric static and functional casts |
| REFUSE | 7 | O0/O2/ASan+UBSan agree | loud cast refusals |

The rows cover numeric static and functional casts, pointer static,
reinterpret and const casts, enum and boolean conversions, and a
non-integral destination. No C++ semantic definition changed. The
parser-native refusals for `CXXReinterpretCastExpr` and `CXXConstCastExpr`
are reported directly by the front door.
