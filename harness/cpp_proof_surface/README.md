# C++ proof-surface differential rows

These five unchanged source rows exercise the constructs named by the C++ IR
study. Each row is run through the pinned Clang 21.1.8 C++23 extractor/model
front door and compiled by the pinned native oracle at O0, O2, and ASan+UBSan.
A model `MATCH` requires an admitted model value and native agreement. A loud
extractor or model refusal is recorded with its exact diagnostic and is never
counted as a match.

The current C++ front door has no admitted execution for these constructs. The
rows therefore record the refusal boundary and native result without turning a
witness into a semantic claim.
