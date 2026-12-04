# C++ bool and scoped-enum wall receipt

The source-derived battery in `harness/cpp_bool_enum_frontdoor_test.py` was
replayed against the shared C++23 front door with pinned Clang 21.1.8. It covers
a `bool` object and a scoped enum object with an explicit underlying type.

| row | native oracle | shared front door |
| --- | --- | --- |
| bool-object | O0/O2/ASan+UBSan agree | MATCH |
| enum-class-object | O0/O2/ASan+UBSan agree | MATCH |

The result is `2/2` source-derived MATCH with native agreement. These rows
exercise the shared scalar/object boundary and add no C++ semantic definition.
