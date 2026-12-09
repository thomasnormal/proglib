# C torture survey

Generated from the pinned `gcc.c-torture/execute` manifest.

- verdicts: 228/300 MATCH (passed 228, failed 0, oracle 0)
- excluded from denominator: no-entry-point 0
- manifest SHA-256: `31cc0c8d953a1b6c1266cb583b5cd0e9098319fbdfead108dddcd87ccd2cc436`
- measured commit: `3235bcdc7`
- measured at: `2026-12-09T09:10:00Z`

## Verdict counts

| verdict | files |
| --- | ---: |
| `no-entry-point` | 0 |
| `not-ingested` | 2 |
| `not-parsed` | 31 |
| `oracle-tests-compiler` | 1 |
| `passed` | 228 |
| `refused-libc` | 3 |
| `refused-ub` | 11 |
| `refused-unsupported` | 24 |

## Counts by corpus

| corpus | verdict | files |
| --- | --- | ---: |
| `gcc.c-torture/execute` | `not-ingested` | 2 |
| `gcc.c-torture/execute` | `not-parsed` | 31 |
| `gcc.c-torture/execute` | `oracle-tests-compiler` | 1 |
| `gcc.c-torture/execute` | `passed` | 228 |
| `gcc.c-torture/execute` | `refused-libc` | 3 |
| `gcc.c-torture/execute` | `refused-ub` | 11 |
| `gcc.c-torture/execute` | `refused-unsupported` | 24 |

## Static wall ranking

`sole` counts files whose only static wall is the named wall; `present` counts all files containing it.

| wall | sole | present | example files |
| --- | ---: | ---: | --- |
| `type-layout` | 91 | 153 | 20000113-1.c, 20000121-1.c, 20000223-1.c, 20000227-1.c, 20000403-1.c |
| `cast:IntegralToPointer` | 2 | 4 | 20000314-1.c, 20000622-1.c, 20010329-1.c, 20021010-2.c |
| `libc-call: __builtin_return_address` | 1 | 3 | 20010122-1.c, 20030323-1.c, 20030811-1.c |
| `libc-call: link_error` | 1 | 1 | 20030330-1.c |
| `string-literal` | 0 | 34 | 20000121-1.c, 20000223-1.c, 20000227-1.c, 20000703-1.c, 20000722-1.c |
| `cast:IntegralToFloating` | 0 | 11 | 20000605-1.c, 20000731-1.c, 20010118-1.c, 20020225-2.c, 20020227-1.c |
| `cast:FloatingCast` | 0 | 6 | 20000605-1.c, 20020411-1.c, 20020413-1.c, 20030125-1.c, 20040709-1.c |
| `cast:FloatingToIntegral` | 0 | 6 | 20000605-1.c, 20010118-1.c, 20031003-1.c, 20040709-1.c, 20040709-2.c |
| `unsupported:PackedAttr` | 0 | 5 | 20010518-2.c, 20020227-1.c, 20030224-2.c, 20040625-1.c, 20040709-2.c |
| `cast:PointerToIntegral` | 0 | 3 | 20000622-1.c, 20011121-1.c, 20030811-1.c |
| `libc-call: __builtin_classify_type` | 0 | 2 | 20040709-1.c, 20040709-2.c |
| `unsequenced-effects` | 0 | 2 | 20001228-1.c, 20020406-1.c |
| `unsupported:AlignedAttr` | 0 | 2 | 20010904-1.c, 20010904-2.c |
| `libc-call` | 0 | 1 | 20010122-1.c |
| `libc-call: __builtin_conjf` | 0 | 1 | 20020411-1.c |
| `libc-call: __builtin_trap` | 0 | 1 | 20020418-1.c |
| `libc-call: alloca` | 0 | 1 | 20010122-1.c |
| `unsupported:AddrLabelExpr` | 0 | 1 | 20040302-1.c |
| `unsupported:IndirectGotoStmt` | 0 | 1 | 20040302-1.c |

## Dynamic first-refusal ranking

The run's first refusal, normalized by construct; `sole` counts rows whose first refusal is this wall.

| wall | sole | present | example files |
| --- | ---: | ---: | --- |
| `frontend` | 31 | 31 | 20000112-1.c, 20000314-3.c, 20000412-3.c, 20000717-3.c, 20000726-1.c |
| `undefined-behavior` | 11 | 11 | 20000910-1.c, 20010325-1.c, 20010924-1.c, 20020406-1.c, 20020508-2.c |
| `unsequenced-effects` | 7 | 7 | 20010409-1.c, 20011024-1.c, 20011126-2.c, 20020129-1.c, 20030606-1.c |
| `unsupported:isolated non-null integer-to-pointer cast requires PNVI-ae exposure and recovery` | 3 | 3 | 20000622-1.c, 20010329-1.c, 20021010-2.c |
| `ingestion` | 2 | 2 | 20040705-1.c, 20040705-2.c |
| `libc-call: __builtin_classify_type` | 2 | 2 | 20040709-1.c, 20040709-2.c |
| `unsupported:long double floating literal` | 2 | 2 | 20030914-1.c, 20040208-1.c |
| `unsupported:statement expression body contains a declaration or control statement` | 2 | 2 | 20000703-1.c, 20020320-1.c |
| `cast:FloatingRealToComplex` | 1 | 1 | 20020227-1.c |
| `libc-call: __builtin_return_address` | 1 | 1 | 20010122-1.c |
| `unsupported:AddrLabelExpr` | 1 | 1 | 20040302-1.c |
| `unsupported:extern object 'aa' has no definition in the translation unit` | 1 | 1 | 20000403-1.c |
| `unsupported:floating cast has incompatible source and destination` | 1 | 1 | 20020413-1.c |
| `unsupported:goto skips an initialized block declaration` | 1 | 1 | 20040811-1.c |
| `unsupported:indeterminate lvalue read requires a representation choice` | 1 | 1 | 20011008-3.c |
| `unsupported:no size for element type '_Complex double'` | 1 | 1 | 20020411-1.c |
| `unsupported:pointer-integer value requires an unchanged cast back` | 1 | 1 | 20011121-1.c |
| `unsupported:sizeof` | 1 | 1 | 20040411-1.c |
| `unsupported:unary '__real' is not an lvalue` | 1 | 1 | 20030910-1.c |

## Runner errors

These rows were not scored. A wall-clock kill is a runner error, not a timeout or model/compiler mismatch.

| file | detail |
| --- | --- |
