# C++ function-pointer wall receipt

The source-derived battery in `harness/cpp_function_pointer_wall_test.py` was
replayed against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 1 | O0/O2/ASan+UBSan agree | null function-pointer comparison |
| REFUSE | 3 | O0/O2/ASan+UBSan agree | direct function-pointer calls |

The rows cover free-function, address-of, and static-member function-pointer
calls plus a null-pointer comparison. The call rows retain Clang's resolved
function-pointer nodes and refuse the unimplemented C++ call rule. No C++
semantic definition changed.
