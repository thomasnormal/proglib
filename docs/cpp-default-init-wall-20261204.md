# C++ default-member-initializer wall receipt

The source-derived row in `harness/cpp_default_init_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8. The program uses
an aggregate with two default member initializers.

| row | native oracle | shared front door |
| --- | --- | --- |
| default-member-initializer | O0/O2/ASan+UBSan agree | loud `EXTRACT` refusal |

The parser-native boundary reports the unsupported field child explicitly. No
C++ execution result is claimed and no semantic definition changed.
