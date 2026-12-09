# Live undefined-behavior wall price

The refreshed pinned C1 survey has eleven sole first refusals classified as
undefined behavior. The model emits a typed UB or memory-fault witness for
each row. Native results are intentionally not collapsed into a value claim,
because several rows vary by compiler and optimization level.

| source | model witness | Clang/GCC O0/O2 observation |
| --- | --- | --- |
| `20000910-1.c` | out-of-bounds pointer decrement | 0 / 0 / 0 / 0 |
| `20010325-1.c` | effective-type violation | 0 / 0 / 0 / 0 |
| `20010924-1.c` | out-of-bounds flexible-array access | 0 / 0 / 0 / 0 |
| `20020406-1.c` | effective-type violation | native success, sanitizer diagnostic |
| `20020508-2.c` | signed shift overflow | native success, sanitizer diagnostic |
| `20020508-3.c` | negative shift operand | native success, sanitizer diagnostic |
| `20030404-1.c` | indeterminate automatic read | 0 / 0 / 0 / 0 |
| `20031003-1.c` | floating-to-integral range UB | compiler/optimization outcomes differ, sanitizer diagnostic |
| `20040409-1w.c` | signed overflow | compiler/optimization outcomes differ, sanitizer diagnostic |
| `20040409-2w.c` | signed overflow | compiler/optimization outcomes differ, sanitizer diagnostic |
| `20040409-3w.c` | signed overflow | compiler/optimization outcomes differ, sanitizer diagnostic |

The approved native oracle is Clang 21.1.8 and GCC at C23/C2x `-O0` and `-O2`.
Clang ASan plus UBSan with `-fno-sanitize-recover=all` supplies diagnostics for
the rows where its checks cover the operation. Lack of a diagnostic does not
turn a standard UB case into a defined result.

The model's typed refusals follow C23 §6.5p2, §6.5.4, §6.5.6, §6.2.6.1,
§6.3.1.4, and the relevant object-lifetime and effective-type clauses. This is
the required universal-correctness boundary. No semantic change or survey flip
is claimed.
