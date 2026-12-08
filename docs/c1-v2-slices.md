# C1 v2 slice plan

Base for this plan is public master `7953061b0` (2026-12-05). The held lane branch is 147 commits ahead and 333 commits behind that base. Historical C1 commits are evidence for the cut only. They are not a landing order because the held branch is not a valid base for a new slice.

Every slice below is recut on the current base, contains at most ten commits and at most 600 changed semantic lines, and carries its own differential rows. A slice is audit-ready only after every C phase in `tools/ci.sh`, the three standing C batteries, and the slice rows pass. A refusal-only containment may land without the semantic audit when its rows are wrong on public master and no defined row becomes refused.

## Shared conservativity contract

The real previous evaluator is the `evalExpr` definition in `LeanModels/C/C23/Expr.lean` at `e1b104660^`, the definition used before the C1 VLA work. Each semantic slice keeps a verbatim copy under `evalExprLegacy_<slice>` until that slice lands. The slice theorem is restricted to a decidable class stated beside the theorem and compares the new route with that retained definition. An alias to the new evaluator and `rfl` are not conservativity evidence. A compiled non-trivial row accompanies each theorem. Intended differences name their battery rows and the C17 clause that requires the difference.

Ingestion slices state envelope conservativity instead. When a clang declaration or expression identity is present, the new envelope equals the previous envelope on the unchanged-node class. Offset, spelling, and traversal fallbacks are outside that class and refuse with the node kind and clause. No extractor slice silently drops a node.

## Landing order

| slice | scope on the current base | rows and oracle evidence | conservativity and sequencing obligation |
| --- | --- | --- | --- |
| A0 | This plan and the already-landed audit batteries. Do not replay the held C2/C3 or audit-8 commits because public master contains their landed equivalents. | `harness/c_audit8_battery.json`, the C2 battery, and the C3 manifest are the standing rows. | Tests and documentation only. Run phase registration before any semantic slice. |
| A1 | Refusal-only containment for public-master VLA wrong answers, beginning with the 43 audit-8 rows and the J03 row. | Audit-8 rows for non-positive bounds, division by zero, violated `[static]`, and J03. Clang/GCC outputs and the standard clause are recorded in each row. | The changed route is refusal-only. Defined rows remain admitted. C17 6.7.6.2 and 6.5 supply the UB clauses. |
| S1 | Declaration identity for enum values. The same Clang invocation's structured probe emits each `EnumConstantDecl` value keyed by its declaration ID. The separate record-layout probe no longer emits enum values, and the extractor refuses if the parser-native identity observation is absent. | Audit-8 `xp06`, `xp07`, `xp08`, `xp09`, and `xp16`, including macro-expanded and shadowed enum constants. `xp06` remains MATCH 49. The other four retain their existing model refusal boundary. | Envelope equality on same-declaration identity. The old evaluator is unchanged. No size expression is evaluated here. Source-offset enum joins are outside the admitted class and refuse loudly. |
| S2 | One node-to-node bound conversion and no-drop validation for parser VLA expressions. | Audit-7 R2/R9 and the audit-8 bound-expression rows for casts, `sizeof`, `typeof`, typedefs, compound assignments, and nested declarators. | Every consumed clang node has a converted node. An unconverted node refuses with its kind. The theorem compares identical AST cases only. |
| S3 | Declarator-site caching of each size expression, including `typeof` and `sizeof` reads of an existing type. | Audit-8 `xv25`–`xv29`, `xy01`–`xy07`, and the three-call static/typeof rows. | C17 6.7.6.2p2 and 6.8p3. One evaluation at the writing declarator, then state lookup. Compare the cached route with `evalExprLegacy` for the no-side-effect class. |
| S4 | Static storage duration and initialization state. | `xs01`–`xs11`, including the three-call counter, zero initialization, arrays of records, and recursion. | C17 6.2.4p3 and 6.7.9. The state theorem proves one object identity and one initialization event. Rows that intentionally change public-master answers are listed as intended differences. |
| S5 | Undefined-bound containment and parameter `[static]` checks. | `xv15`–`xv24`, `xv38`–`xv43`, and the 14 earlier master-wrong parameter rows. | C17 6.7.6.2p4 and 6.7.6.3p7. Zero, negative, division-by-zero, null, and too-small `[static]` arguments refuse before evaluating the body. |
| S6 | Unspecified and unsequenced bound evaluation. | Audit-7 R8 and audit-8 `xu01`–`xu09`, `xv21`, `xv61`. | C17 6.9.1p10 with 6.7.6.2, and 6.5. Cheap sufficient condition admits only independent read/write sets. Otherwise refuse and name both expressions. A left-to-right compiler result is not evidence. |
| S7a | Pointer subtraction for parser-native pointer-to-VLA rows, including same-array provenance, one-past positions, compatible complete element types, and declaration-time extents. | Pointer-difference rows from the S7 clean-room battery and fixed-array controls, with Clang/GCC O0/O2 and sanitizer evidence. | C23 N3220 §6.5.7p9–10. The candidate changes only the pointer-subtraction arm of `evalArith`. |
| S7b | Array indexing through pointer-to-VLA rows, including row-subobject bounds and array-to-pointer decay. | Indexing rows remain preparation evidence until this separate slice has its own rule, rows, and audit. | C23 N3220 §6.5.6 and §6.3.2.1. This slice is deferred and must not be included in S7a. |
| S8 | Legacy theorem and final integration receipts. | Full 342-row, 171-row, and 139-row batteries, plus the ordinary C manifest. | Prove all slice conservativity theorems against retained definitions, then run every C phase. Publish refused-to-wrong and right-to-wrong deltas before requesting the next audit. |

S1 is the first semantic slice offered to the audit. S2 through S7 remain independent and may be audited one at a time. No C++ semantic work stacks on these slices. C++ wall receipts whose equivalent rows already landed on public master are closed as superseded, not replayed from the over-cap branch.

S2 is accepted and landed as `7953061b0`. It carries parser-native expression and declaration identity for the supported VLA-bound subset, validates no-drop payloads, and refuses unsupported or multiple-bound shapes. S3 remains held until a fresh current-master recut is prepared and independently audited.

S3 through S8 were cut as planning-boundary packages on `5bbbe56a2` under the
external audit workspace, one package per slice. Their independent
audits rejected them because they contain no candidate implementation, source
or envelope rows, model output, parser/plugin hashes, CI receipts, or landable
patch. They remain planning contracts only. Each future recut must supply the
implementation and complete evidence named by its audit report before it is
called audit-ready.

## Audit 9 repair gates

The rejected C1 v2 audit identified four gates that apply before any semantic
slice is offered again. F1 requires every enum, literal, and layout observation
to use same-process parser identity or refuse, with no source-offset, spelling,
or traversal fallback. F2 requires each slice to retain the real pre-slice
evaluator and prove conservativity against that independent definition. F3
requires the no-drop bound gate and record-layout determinism self-test to pass
against the rebuilt probes, distinguishing constant layouts from VLA bounds.
F4 requires a refreshed standing baseline whose manifest and plugin hashes
reproduce the claimed new and stale red counts. The audit-9 fresh battery and
mutation rows remain evidence only until these four gates are green.

## S2 recut status

The first held S2 commit, `e1b104660`, is not replayable on current master. Its
extractor joins bound types and declaration references by source offsets, while
the accepted S1 path requires same-process declaration identity and refuses
offset fallbacks. The S2 implementation must therefore be written against the
current parser-native identity path. A cherry-pick of the held S2 history is
not an admissible recut. The no-drop gate and the bound-expression rows remain
open until that identity-based implementation exists.

## S7 current recut status (2026-12-08)

The first S7 implementation recut was rejected because it changed `indexAddr` even though the accepted design `16c5f0a0a` limits this slice to pointer subtraction. The current candidate is `536b2391b` on its named public base and changes only the pointer-subtraction arm of `evalArith`. It uses the existing parser-native VLA extent cache for C23 §6.5.7p9–10 pointer differences and leaves `indexAddr` byte-identical to base. Array indexing and array-to-pointer decay remain a separate future slice with its own rule, rows, and audit.

## S7b indexing recut status (2026-12-08)

The deferred indexing candidate is frozen at `1a3d5a925` on exact public base
`74964b556`. Its audit packet is identified by the candidate and base hashes in the lane audit record.
The candidate changes only `indexAddr`. The dedicated 40-row battery covers
row-subobject bounds, array-to-pointer decay, fixed controls, and refusal
boundaries. The corrected replay reports 22 intended refusal-to-value
admissions, all matching pinned Clang/GCC O0 and O2, with sanitizer compilation
clean for all 40 rows. The candidate gate completed all 42 jobs and the packet
checksums pass. This remains an audit offer until a verdict is present. It must
not be combined with the accepted S7a pointer-difference patch.
