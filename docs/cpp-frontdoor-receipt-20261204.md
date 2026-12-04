# C++23 shared-front-door census receipt

The full `harness/cpp_frontdoor_test.py` census ran on public master with the
pinned Clang 21.1.8 profile and the shared C runner. It compiled the 371 rows
as C++23 and compared native returns with the C and C++ envelopes.

- C++23 accepted: 303/369 compilable inputs from the 371-row C manifest.
- Shared-model/native common MATCH: 69.
- The accepted set and common-MATCH IDs are printed by the harness output for
  reproducibility. Rows with unsupported C++ calls, references, classes, and
  other C++-only constructs remain outside the shared semantics tier.

This is a measurement receipt. It adds no C++ semantics and claims no oracle
result beyond the native compiler run and the shared model comparison. The
committed clean-room wall table remains the available `sole`-style ranking,
with object/member, non-integral signatures, generated constructors, and
attributes as its largest refusal families.
