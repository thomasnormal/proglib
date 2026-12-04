# C++ direct-call wall receipt

The source-derived call battery in `harness/cpp_call_frontdoor_test.py` was
replayed on public master with pinned Clang 21.1.8. It covers a direct call and
an overload-resolved call.

| row | native oracle | shared front door |
| --- | --- | --- |
| call-direct | O0/O2/ASan+UBSan agree | loud `REFUSE` |
| call-overload | O0/O2/ASan+UBSan agree | loud `REFUSE` |

The result is `0/2` MATCH and `2/2` loud refusals. No C++ execution result is
claimed. Overload resolution is performed by Clang, while the shared front
door retains the call node and refuses the unimplemented C++ call rule.
