# C++ proof-surface differential rows

These nine source rows exercise the constructs named by the C++ IR
study. The original five rows remain unchanged, and four additional rows cover
`continue`, an early `return` from a loop, a `for` `break`, and `||` side
effects. Each row is run through the pinned Clang 21.1.8 C++23 extractor/model
front door and compiled by the pinned native oracle at O0, O2, and ASan+UBSan.
A model `MATCH` requires an admitted model value and native agreement. A loud
extractor or model refusal is recorded with its exact diagnostic and is never
counted as a match.

The current C++ front door has no admitted execution for these constructs. The
rows therefore record the refusal boundary and native result without turning a
witness into a semantic claim.

`class_by_value_matrix.py` adds eight parser-node combinations for direct,
copy, move, parameter, return, temporary, and multiple-object construction.
Its receipt is `class_by_value_matrix.json`. All rows remain loud REFUSE or
EXTRACT on the current tip. Native Clang O0/O2 and ASan+UBSan runs are retained
for each row.

`destructor_scope_matrix.py` adds six parser-node combinations for destructor
scope exits through return, break, continue, goto, nested scope, and loop
scope. Its receipt is `destructor_scope_matrix.json`. Every row remains the
exact user-provided-destructor extraction refusal, with native Clang O0/O2 and
ASan+UBSan evidence retained.
