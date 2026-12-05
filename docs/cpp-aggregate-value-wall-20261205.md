# C++ aggregate-value wall receipt

The source-derived battery in `harness/cpp_aggregate_value_wall_test.py`
covers struct copy, struct return, struct parameter passing, and union copy.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| REFUSE | 4 | Clang 21.1.8 O0/O2/ASan+UBSan agree | aggregate-value boundary |

No C++ semantic definition changed and no oracle result is claimed beyond the
native agreement and the loud front-door refusals.
