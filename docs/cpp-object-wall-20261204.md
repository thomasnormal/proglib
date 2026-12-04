# C++ object and member wall receipt

The source-derived battery in `harness/cpp_object_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 1 | O0/O2/ASan+UBSan agree | const scalar object |
| REFUSE | 6 | O0/O2/ASan+UBSan agree | object/member boundaries |

The refusal rows cover member-function access, member writes, local struct and
array objects, local static storage, and a statement attribute. No C++
semantic definition changed.
