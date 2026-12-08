# C1-S7b VLA indexing design

This document defines the deferred indexing slice. It is separate from S7a, whose candidate changes pointer subtraction only. No implementation is included here.

## Standard rule

C23 N3220 §6.5.2.1p2 gives the subscript operator its own semantic case. Its result is the lvalue reached by applying the pointer-plus-integer rule of §6.5.6p8 to the pointer operand and then applying indirection. The implementation follows the AST `ArraySubscriptExpr` node directly and uses that clause relation without rewriting the ingested node into a different program construct.

For pointer addition, §6.5.6p8 permits a pointer to an element of an array object, or one past it, to be advanced by an integer when the resulting position remains in the same array or one-past position. §6.5.6p9 supplies the matching one-past boundary. A VLA row's stride and row-subobject extent come from the parser-native declaration identity and the declaration-time bound recorded by the S3 cache. A later assignment to the bound expression does not change the stored row extent.

## Cases and boundaries

| operand/context | rule | evidence or refusal |
| --- | --- | --- |
| fixed array or pointer with parser-native complete element layout | use the existing fixed element stride and object bound | native value rows at O0/O2 and sanitizer-clean |
| pointer to a declaration-backed VLA row | use the cached declaration-time byte stride and row bound | fresh rows with two declarators and changed bound variables |
| nested VLA row | resolve each parser-identified row extent independently | inner and outer row controls, including two distinct declarators |
| index at the first, last, or one-past position | admit only when the resulting position satisfies §6.5.6p8–9 | defined index controls and one-past boundary rows |
| index beyond the one-past position | refuse before loading | native sanitizer/UB evidence and loud model refusal |
| pointer alias with no parser-native declaration identity | refuse | no sound extent or row provenance is available |
| incompatible runtime bound or stride | refuse | mutation rows with native value or UB classified separately |
| pointer-to-struct or pointer-to-union element | require parser-native complete layout and object extent | aggregate layout rows, otherwise refuse |
| unsequenced or unspecified index/bound effects | refuse unless the existing sequencing rule proves independence | C23 §6.5 and the existing bound-effect battery |

Array-to-pointer decay is consumed from the parser's `ArraySubscriptExpr` and its attached type facts. No source spelling or reconstructed declaration is used as an identity. A missing or ambiguous parser observation is a loud refusal.

## Required audit packet

The implementation packet must contain the current public base and a patch that changes only the indexing route. Its rows must include fixed arrays, one-past controls, two independent VLA declarators, nested rows, changed bound variables, aliases, incompatible bounds, aggregate elements, and sanitizer runs under pinned Clang 21.1.8 at O0 and O2. Pointer subtraction remains S7a evidence and is not included in this candidate's patch.


## Rejection correction

The first S7b recut admitted `p[0][3]` for `int n=3; int b[2][3];
int (*p)[n]=b`, although UBSan reports an out-of-bounds index. The outer
`p[0]` result retained the whole allocation bound, so the final element access
had no row-subobject bound. The corrected route must carry the declaration-backed
row extent through the outer `ArraySubscriptExpr`: after a row position is
formed inside the outer array, its pointer bound is the exclusive end of that
row. A one-past outer position keeps the outer bound, so it cannot be widened
into a dereferenceable row. The final `Mem.subscript` and `resolve` then reject
both positive and negative column overflow through the existing C23
§6.5.6p8–9 and §6.5.2.1p2 path.

The permanent source-derived controls are in
`harness/c_audit_battery/audit13/s7b_oob`. They contain positive and negative
column overflow, positive and negative row overflow, second-row column
overflow, one-past combined overflow, and defined last-column/last-row controls.
The pinned Clang 21.1.8 ASan+UBSan replay reports a diagnostic and nonzero exit
for all six overflow rows, while the two controls return 41 and 42 with empty
stderr. These rows are required in the next S7b packet and are not optional
mutation evidence.
