# Public C++ target wall table

This table records the clean-room first-target census from the pinned Clang
21.1.8 C++23 profile. The target is one translation unit containing 14 source
bodies. The current C++ front door extracts an envelope, but `tools/leanc
--lang c++` has no execution runner, so zero of one translation units load to a
runtime verdict.

The tests-only wall manifest is `harness/cpp_walls_public.json`. Its source
hash and Clang profile bind the rows to the measured target while its runtime
field records that no C++ oracle result is claimed.

| translation unit | loaded / total | first refusal family | bodies |
| --- | ---: | --- | ---: |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | non-integral parameter type | 3 |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | instance method / implicit object semantics | 5 |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | attributed declaration | 2 |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | non-automatic local static storage | 1 |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | non-integral result type | 1 |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | non-integral pointer parameter type | 1 |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | missing implicit-object reference semantics in `main` | 1 |
| clean-room fixed-capacity ring-buffer target | 0 / 1 | implicit constructor body admission (generated bodies) | 3 |

The source-body denominator is 14. The three implicit constructor rows are
generated Clang bodies and are shown separately from that denominator.

The table therefore reports `CPP-WALLS 0/1`. It records refusal families by
Clang-derived body shape and does not claim a native or Lean execution result.
The next shared-architecture families are object/member semantics, pointer and
array access, explicit casts, calls, attributes, and a C++ runner.

## Shared architecture pricing

| family | first-refusal bodies | Clang node evidence in the target | next tests-only boundary |
| --- | ---: | --- | --- |
| object and member semantics | 6 | `MemberExpr` 58, `CXXThisExpr` 14 | implicit object, member reads/writes, and member calls |
| non-integral signature types | 5 | `ParmVarDecl`, `QualType` | references, pointers, and record parameters/results |
| declaration attributes | 2 | `AttributedStmt`, `AlwaysInlineAttr`, `NoInlineAttr`, `ColdAttr`, `CXX11NoReturnAttr` | attribute-specific no-op or contract rows |
| local static storage | 1 | `VarDecl`, `DeclStmt` | static-object lifetime and initialization |
| generated constructor bodies | 3 | implicit `CXXConstructorDecl` | explicit constructor/body boundary |
| execution runner | 1 translation unit | complete C++23 envelope, no admitted C++ runner | one shared C++ execution entry point |

The body telemetry also contains `ArraySubscriptExpr` 16, cast nodes
(`CXXStaticCastExpr` 4 and `CXXFunctionalCastExpr` 3), and `CallExpr` 5.
Those nodes are downstream of the signature and object walls in this target.

## Current public front-door measurement

The current public C++23 front-door replay over the C manifest accepted 303 of
369 compilable inputs and produced 69 shared C/C++ model/native MATCHes. The
remaining rows are refusals, extraction boundaries, or rows without a claimed
native oracle result. This measurement is recorded in
`docs/cpp-frontdoor-public-20261204.md` and does not change the clean-room wall
denominator above.
