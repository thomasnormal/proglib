# C++20 front-door decision, 2026-12-07

Pinned Clang 21.1.8 accepts the scalar multiply-accumulate source in both
C++20 and C++23, and the unchanged native function returns the same result.
The C++ extractor deliberately accepts only `c++23`, so a `c++20` request is a
loud CLI refusal.

The scalar structured-type reproducer exposed a schema mismatch. The approved
plugin emits parser-native `TypeLayout` observations alongside semantic
`StructuredType` rows. The extractor now validates those layout observations
and excludes them from the semantic row list. Malformed layout observations
still refuse. The regression is covered by
`harness/c_structured_type_records_test.py`.

The `std::array` template reproducer parses as both C++20 and C++23, but the
structured-type plugin crashes while asking Clang for dependent-type layout.
That remains a loud front-door refusal pending a parser-plugin fix. The C++20
decision is a pinned C++23 front end for the measured common subset. It does
not certify arbitrary C++20 programs because edition-sensitive syntax,
feature-test macros, overload sets, library contracts, and defect resolutions
can change meaning between editions.
