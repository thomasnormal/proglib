# C++ function-pointer wall receipt

The source-derived battery in `harness/cpp_function_pointer_wall_test.py` was
replayed against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 4 | O0/O2/ASan+UBSan agree | free-function, address-of, integral-cast, and null comparison |
| REFUSE | 1 | O0/O2/ASan+UBSan agree | static-member function-pointer call |

The five rows retain Clang's resolved function-pointer nodes. Four calls and
comparisons are admitted by the shared front door, while the static-member
call remains a loud refusal because that evaluator path is not converted.
