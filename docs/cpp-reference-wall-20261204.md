# C++ reference wall receipt

The source-derived reference battery in `harness/cpp_reference_frontdoor_test.py`
was replayed against the shared C++23 front door on 2026-12-04 with pinned
Clang 21.1.8. The three rows cover a reference parameter, a local reference,
and a reference return.

| row | native oracle | shared front door |
| --- | --- | --- |
| reference-parameter | O0/O2/ASan+UBSan agree | loud `REFUSE` |
| reference-local | O0/O2/ASan+UBSan agree | loud `REFUSE` |
| reference-return | O0/O2/ASan+UBSan agree | loud `REFUSE` |

The result is `3/3` loud refusals with no C++ execution result claimed. The
first shared architecture wall is reference aliasing and lifetime semantics.
This receipt adds no C++ semantic definition and does not change the runner.
