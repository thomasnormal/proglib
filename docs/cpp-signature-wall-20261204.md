# C++ signature wall receipt

The source-derived battery in `harness/cpp_signature_frontdoor_test.py` was
replayed against the shared C++23 front door with pinned Clang 21.1.8. It covers
void-pointer signatures, declaration attributes, inline and constexpr
functions, and a static member call.

| result | rows | native oracle | shared front door |
| --- | ---: | --- | --- |
| MATCH | 1 | O0/O2/ASan+UBSan agree | void-pointer-result |
| REFUSE | 9 | O0/O2/ASan+UBSan agree | loud refusals |

The nine refusal rows cover the unimplemented C++ direct-call and declaration
attribute boundaries. No new C++ semantic definition was added.
