# C++ object and member wall receipt

The source-derived battery in `harness/cpp_object_wall_test.py` was replayed
against the shared C++23 front door with pinned Clang 21.1.8.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 5 | O0/O2/ASan+UBSan agree | scalar, aggregate, static, and attributed objects |
| REFUSE | 2 | O0/O2/ASan+UBSan agree | unsupported member-function calls |

The two refusal rows cover member-function access and member writes. The prior
refusals for local struct and array objects, local static storage, and the
statement attribute were stale. C++23 N4950 [basic.compound], [basic.stc], and
[dcl.attr.unlikely] are already modelled for these rows.
