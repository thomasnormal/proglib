# C++ integral-expression wall receipt

The source-derived battery in `harness/cpp_expression_frontdoor_test.py` was
replayed against the shared C++23 front door with pinned Clang 21.1.8. It
covers static and functional casts, postfix increment, and chained assignment.

| row | native oracle | shared front door |
| --- | --- | --- |
| static-cast | O0/O2/ASan+UBSan agree | loud `REFUSE` |
| functional-cast | O0/O2/ASan+UBSan agree | loud `REFUSE` |
| postfix-value | O0/O2/ASan+UBSan agree | loud `REFUSE` |
| chained-assignment | O0/O2/ASan+UBSan agree | loud `REFUSE` |

The result is `0` source-derived MATCH and `4` loud refusals. No C++
execution result is claimed. Clang owns the expression-node classification and
the shared front door preserves the refusal boundary for unimplemented C++
expression semantics.
