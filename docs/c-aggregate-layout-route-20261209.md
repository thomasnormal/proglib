# Parser-native aggregate and record-layout route

This route is pre-registered on public master `f8af075a7d0f9d3bf56d73dce60e8c54e4e1269a`.
It is a design and evidence slice. It changes no C semantics and claims no survey
flip. The first semantic recut must be based on this route and must carry its own
exact-base audit packet.

## Definition and boundary

The approved frontend is Clang 21.1.8. The structured-type probe emits a
`RecordLayout` observation from Clang's `ASTRecordLayout`, keyed by the same-run
parser declaration identity. `LeanModels/C/Torture.lean` consumes that identity
through `observedRecordLayout?` and validates it with `checkedRecordLayout?`.
The route therefore uses the parser's record node and layout observation directly.
It does not recover a layout from a type spelling, source offset, or a fabricated
ABI rule. The record-layout determinism self-test passed with the pinned plugin.

The first semantic slice is fixed to complete, non-packed, non-bit-field struct
and union objects whose member and element types are already admitted. It covers
aggregate initialization, member access, array-of-aggregate indexing, pointer
arithmetic within an aggregate array, and static aggregate storage. Flexible
arrays, bit-fields, packed or aligned records, incomplete records, VLA members,
and aggregate values passed or returned by value remain refusal boundaries until
their own clause matrix and rows are added. This keeps one AST node's meaning in
one semantic case and avoids silently lowering an aggregate into scalar stores.

The governing clauses are C23 N3220 §6.5.2.3 for member access, §6.5.6 for
pointer addition and subtraction, §6.7.9 for initialization, §6.5.16.1 for
structure and union assignment, and §6.2.4 for storage duration. The recut must
state the applicable clause beside every changed semantic arm and must preserve
pointer provenance when an aggregate is copied.

## Pre-registered source rows

These unchanged extractor inputs are already present in the permanent audit
battery. Their hashes are part of this registration. The native qualification
used Clang 21.1.8 in C23 mode at `-O0` and `-O2`, GCC in C2x mode at `-O0` and
`-O2`, and Clang `-fsanitize=undefined,address -fno-sanitize-recover=all`.
Every compiler agreed on the exit value and the sanitizer emitted no diagnostic.

| source | sha256 | native exit |
| --- | --- | ---: |
| `harness/c_audit_battery/audit8/xr01_struct_array.c` | `cc5bd8af8e2bec3befc9d13b9008346b2e6a05651904fcbad834e05437a521b1` | 34 |
| `harness/c_audit_battery/audit8/xr02_struct_ptr_arith.c` | `2e9bcf37d39f2156ba70b56c3e168718bc398dbd4e55d4e9976f840f0e9ce524` | 5 |
| `harness/c_audit_battery/audit8/xr05_member_array_ptr.c` | `02e4a972be89dfbf3ebd0679edfc5ecbe3b22460ea918a630756d60a7ee1443e` | 3 |
| `harness/c_audit_battery/audit8/xr07_union_array.c` | `ac9e2df1b2013e9e872e7a73ddd955ad7fa56155bf7a7338c992ecf2fb8fd587` | 7 |
| `harness/c_audit_battery/audit8/xs11_static_struct_counter.c` | `91c8cd12d9bddeae8b7c2349b2ee4455722331dc2ab9e776f999316e407cedad` | 6 |

The native receipt hash is `da40afb8c85191c99b9287fb4b5f7f71b2fb7fb6f2ff7360ecd9f8d323aefce6`.
The receipt records oracle execution only. No Lean model result is claimed by
this design slice.

## Required recut matrix

| node and context | required result | clause evidence |
| --- | --- | --- |
| complete struct definition, scalar fields | parser-native size and field offsets; member read/write | §6.5.2.3 |
| struct array object and subscript | element stride and member access preserve the same object provenance | §6.5.6, §6.5.2.1 |
| union array object | active-member access follows the union node and refuses unsupported representation changes | §6.5.2.3 |
| aggregate initializer | each initializer is consumed in parser order, with implicit zero initialization retained by position | §6.7.9p10 |
| static aggregate object across calls | one allocation and one initialization event | §6.2.4p3, §6.7.9 |
| assignment, pass, and return by value | byte/value transfer retains pointer provenance, or refuses until that operation is modeled | §6.5.16.1 |
| incomplete, packed, bit-field, flexible-array, or VLA record | loud parser/model refusal naming the node and clause | §6.2.5, §6.7.2.1 |

The semantic candidate must add rows for every matrix arm before an audit offer.
A generic `no layout` refusal cannot be relabeled as a semantic match. The
candidate and exact public base each need a changed-target build, parser/plugin
hashes, Clang and GCC O0/O2 results, sanitizer results, and separate parser,
model, value, and extraction counts.

Survey delta for this evidence/design slice is not claimed. The next item is the
smallest implementation recut that covers the first two matrix rows while
retaining the refusal boundary for all later rows.
