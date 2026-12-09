# Live C unsequenced-effects price

This item uses the pinned C1 sources at revision
`9e54d865af9361413b9c84e11dddfe652cb4ca81`. The live survey measured seven
sole first refusals as `unsequenced-effects`. Every row below is defined under
Clang 21.1.8 C23 and GCC C2x at `-O0` and `-O2`. Clang ASan plus UBSan with
`-fno-sanitize-recover=all` emitted no diagnostic for each row.

| source | source sha256 | parser form | model result | native exits |
| --- | --- | --- | --- | --- |
| `20010409-1.c` | `69ea3edd9718045635f1aaf4f5d81da4e617a06ff7e2bbc27ba909a1231add8d` | call arguments with nested member/index writes and calls | refusal: call arguments | 0/0/0/0 |
| `20011024-1.c` | `318630ae7d1dd6ab618fb7ff8ebfc135c6154cc1e7479fa430e7c8196a6291e7` | binary call result and library writes | refusal: binary operands | 0/0/0/0 |
| `20011126-2.c` | `52fc3596a01688ff5a126d07bc7b88811bed3bd82fba8bd18dc097201da6c4f9` | assignment-like loop updates through post-increment pointers | refusal: assignment | 0/0/0/0 |
| `20020129-1.c` | `a7719700b9f83009fc010d981c005f6fb9c225b32ab6e352788c072f94bb121b` | member writes through two aggregate pointer parameters | refusal: assignment | 0/0/0/0 |
| `20030606-1.c` | `341fec31cd56cc2cd043df3a94a0706e096fb9c6a189162ed4c324b2fd6c0124` | post-increment pointer designators in a conditional expression | refusal: binary operands | 0/0/0/0 |
| `20040313-1.c` | `ac45f1d7f24589a4abbdd8358a84607584f1dcc37adb795bc698ec1e4750a7ca` | array-subscript lvalue with post-increment in assignment | refusal: assignment | 0/0/0/0 |
| `20041011-1.c` | `b63f53b18e2f0adfe899cddee05a384b7c0af6f82a4699a42bb1af37dd741b47` | macro-expanded declarations and volatile array accesses in loop | refusal: binary operands | 0/0/0/0 |

The four exit columns are Clang O0, Clang O2, GCC O0, and GCC O2. All are
zero, and the sanitizer run also exits zero with empty diagnostics. The rows
therefore test over-refusal, not undefined-behaviour containment.

## Clause matrix

C23 §6.5p2-3 makes evaluations of most operator operands unsequenced. A scalar
object modified at most once, with every other access used only to compute the
value to be stored, is required by §6.5p2. C23 §6.5.16p3 gives the assignment
operator's side effect sequencing. C23 §6.5.2.2p10 leaves the order of function
argument evaluations unspecified while sequencing each argument's evaluation
before the call body. C23 §6.5.17 gives the comma and conditional sequencing
cases that are excluded from the generic binary gate.

| AST context | parser facts to retain | current sound gate | required decision |
| --- | --- | --- | --- |
| ordinary binary operator | `BinaryOperator` children, direct writes, reads, indirect designators | `binaryHasUnsequencedWrite` | admit only when every admissible order has the same observation, otherwise refuse |
| assignment | parser lvalue plus RHS expression | `assignmentHasUnsequencedWrite` | preserve assignment's own sequencing and reject only a conflicting unsequenced access |
| compound assignment | `CompoundAssignOperator` lvalue, RHS, computation types | `compoundAssignmentHasUnsequencedWrite` | apply the compound operator's read-modify-write rule before conflict testing |
| call arguments | `CallExpr` argument list and resolved callee effects | `hasArgConflict` | quantify over all unspecified argument orders; calls themselves do not interleave |
| direct scalar key | parser declaration identity in `DeclRefExpr` | `readKeys` and `directWriteTargets` | identity equality is admissible when the clause permits it |
| pointer, subscript, or arrow target | runtime pointer/index and object range | `hasIndirectDesignator` and `hasArrowDesignator` | keep the conservative refusal until a sound alias/range proof exists |
| union member pair | parser record identity and member names | `unionMemberConflict` | retain the union-specific conflict rule and active-member semantics |

The current evaluator already uses these parser-node predicates in
`LeanModels/C/C23/Expr.lean`. It does not choose a left-to-right result for a
conflicting row. An admission patch must carry a proof or a restricted parser
class showing that every standard-admissible order agrees. A native exit match
alone cannot establish that property.

The measured rows contain pointer, member, call, volatile, and macro-expanded
forms together. They are therefore a price and attack set, not a single
admission candidate. The next semantic item must isolate one parser class,
add a fresh defined/refusal battery for its operand combinations, and retain
all unresolved aliases as loud refusals.
