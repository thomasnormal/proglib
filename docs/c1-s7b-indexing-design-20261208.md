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
