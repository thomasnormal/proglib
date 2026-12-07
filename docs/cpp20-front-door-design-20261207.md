# C++20 front-door design decision, 2026-12-07

The C++20 report in `fleet2/artifacts/loader-walls-20261207` contains three
families. The scalar translation unit is accepted by pinned Clang 21.1.8 in
both C++20 and C++23. The report attributes the earlier structured-type failure
to a producer/consumer schema skew, where a `TypeLayout` observation appeared
on the structured-types channel before ordinary rows. The current public tree
contains the corresponding schema validation fix. The `std::array` template
translation unit remains a pinned-Clang plugin crash while dependent layout is
queried.

The front door remains pinned to C++23. The extractor does not expose a C++20
profile, and this decision does not add one. C++23 is source-compatible with
the measured scalar subset, which uses integral arithmetic, loops, functions,
and ordinary record/member access. That subset has no edition-sensitive
constructs or library contracts.

A C++23 parse is not a blanket proof for arbitrary C++20 source. Edition
selection can change feature-test macros, overload sets from standard headers,
aggregate and initializer behavior, and the effect of standard defect
resolutions. C++20-only or edition-sensitive constructs therefore remain
outside the measured compatibility claim. Adding a C++20 profile requires a
separate semantics and differential design covering those differences.

The scalar schema issue is a parser-channel contract issue and is fixed in the
current tree. The dependent `std::array` crash remains a loud parser refusal
with no semantic claim. No source-language lowering or silent acceptance is
permitted to work around either family.

The fresh reproduction in this worktree verified native Clang compilation of
the scalar source under both `-std=c++20` and `-std=c++23`. The approved parser
plugin was unavailable in this environment, so no new extractor result is
claimed here. The artifact report remains the evidence for the schema fix and
the dependent-layout crash.
