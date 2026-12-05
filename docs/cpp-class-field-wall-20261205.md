# C++ class-field wall receipt

The source-derived battery in `harness/cpp_class_field_wall_test.py` covers
field reads, writes, arrays, and pointer-based field access through the shared
C++23 front door.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 3 | Clang 21.1.8 O0/O2/ASan+UBSan agree | field reads, arrays, and pointer-based access |
| REFUSE | 1 | Clang 21.1.8 O0/O2/ASan+UBSan agree | field assignment boundary |

No C++ semantic definition changed and no oracle result is claimed beyond the
native agreement and the loud front-door refusals.
