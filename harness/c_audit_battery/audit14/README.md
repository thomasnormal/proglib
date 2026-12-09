# C1 S5/S6 clean-room source rows

These unchanged C23 translation units are permanent differential inputs. They
were delivered as clean-room auditor rows for the C1-S5 `[static N]` parameter
contract family and the C1-S6 unspecified parameter-bound evaluation family.
The source files are retained so the approved extractor and the C torture
runner can replay the rows from the tree. Their source hashes are in the two
`SHA256SUMS` files.

The S5 set covers constant, parameter-derived, nested, qualified,
function-pointer, variadic, and non-static parameter forms. The S6 sets cover
direct, array, member, nested, compound, and dereference writers, including
pointer-alias counterexamples. These rows record the boundaries found by the
audits. They do not claim that every row is currently admitted by the model.

The pinned native oracle is Clang 21.1.8 in C23 mode, with GCC O0/O2 and
Clang AddressSanitizer plus UndefinedBehaviorSanitizer used by the audit
receipts. No generated envelope is committed for these rows.
