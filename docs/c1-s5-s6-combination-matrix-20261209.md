# C1-S5 and C1-S6 recut matrix

This note fixes the clause-first coverage required before another semantic
recut. The source rows are retained under
`harness/c_audit_battery/audit14/`. Every row in a recut is run from its
unchanged source through the approved Clang AST extractor, then against Clang
21.1.8 and GCC at C23 `-O0` and `-O2`. Clang AddressSanitizer plus
UndefinedBehaviorSanitizer is run for the same source. A sanitizer diagnostic
supports a loud undefined-behaviour refusal. It never supplies a value.

## S5 array-parameter contracts

C23 §6.7.6.3p7 gives an array parameter declared with `static` a minimum
number of elements that the caller must provide. The parameter adjustment to a
pointer does not erase the declarator's contract. The extractor must retain
the parser-owned modifier and the model must refuse until this contract is
modelled. The matrix covers the following parser-node combinations.

| dimension | required rows |
| --- | --- |
| modifier | `static N`, no `static` control |
| bound | positive integer, zero, negative, parameter-derived, arithmetic, `sizeof`, conditional |
| element type | `int`, qualified `const`/`volatile`, character and aggregate element |
| declarator shape | direct array parameter, pointer to array, nested array, parenthesized array, typedef-expanded array |
| declaration context | function definition, prototype only, prototype then definition, function-pointer parameter, variadic function |
| nesting | static at outer dimension, static at inner dimension, multiple static dimensions |
| value context | reads, writes, call-through, and a control whose bound is not variably modified |

A valid `static` row must carry a parser-native refusal independent of the
bound spelling or value. A non-static control must retain its prior
classification. A parameter-derived non-static VLA is a separate model
boundary and must not be reclassified as a static-contract refusal.

## S6 parameter-bound evaluation order

C17 §6.9.1p10 evaluates parameter type size expressions on function entry.
C17 §6.8p4 leaves the order of evaluations of distinct parameter declarators
unspecified. C23 carries the same rule in §6.8.1p4. C17 §6.5p2 makes an
unsequenced conflicting read and write, or two writes, undefined. The
containment rule therefore needs complete parser-owned read and write sets per
bound expression. It must refuse when those sets conflict across unordered
bounds or when the implementation cannot establish the object identity.

| dimension | required rows |
| --- | --- |
| writer syntax | `=`, `+=`/`-=`, `*=`, `/=`, `%=` and shifts, prefix/postfix `++`/`--` |
| writer lvalue | declaration, array subscript, member, pointer-member, dereference, nested lvalue |
| writer nesting | direct, assignment in an assignment RHS, comma, conditional, cast, `sizeof` control |
| reader syntax | declaration read, array/member read, dereference read, nested read, `sizeof` non-evaluation control |
| relation | write/read same object, write/write same object, read/read control, distinct objects control |
| aliasing | direct declaration identity, parser-proven array/member identity, unresolved pointer alias |
| declaration scope | same function definition, separate function, prototype only, prototype then definition |
| order | writer before reader in source, reader before writer in source, reversed source order |
| type context | fixed bound, VLA bound, pointer-to-VLA, nested VLA, typedef and cast forms |

The direct, array, member, nested, compound, and dereference rows in
`audit14/c1_s6_alias/` are mandatory regression rows. A conservative refusal
for an unresolved pointer alias is sound. Treating the pointer variable as
the pointee object is not sound. A generic later VLA refusal does not satisfy
the S6 containment obligation, so the recut receipt must distinguish the
parser-native S6 refusal from other model boundaries.

## Recut gate

A candidate is ready for independent audit only after the matrix is replayed
with exact base and candidate identities, the changed-target Lean gate passes
42/42, the source hashes and patch hash are recorded, and the receipt gives
separate counts for parser refusal, model refusal, value match, sanitizer
undefined behaviour, and extraction diagnostics. The candidate must be
replayed on current public master before it is offered. A receipt that labels
an existing generic refusal as a semantic match is rejected.
