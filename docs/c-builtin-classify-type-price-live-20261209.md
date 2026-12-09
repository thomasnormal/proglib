# Live `__builtin_classify_type` wall price

The pinned C1 survey has two sole first refusals for GCC's
`__builtin_classify_type`. Both unchanged bit-field torture programs extract,
then the model refuses at the explicit libc/extension boundary. Clang 21.1.8
and GCC run both sources at C23/C2x `-O0` and `-O2` with exit status zero.
Clang ASan plus UBSan with `-fno-sanitize-recover=all` also exits zero without a
diagnostic.

| source | sha256 | native Clang/GCC O0/O2 | model |
| --- | --- | --- | --- |
| `20040709-1.c` | `847815685fbf49bfa25f2a5c3fcd71f7a5b791f855138b2fe582b377bc5c592a` | 0 / 0 / 0 / 0 | refusal: `__builtin_classify_type` |
| `20040709-2.c` | `e7053c30dcf6effda4a98f7060d3587aea9a6433289236a4c1d661620331c849` | 0 / 0 / 0 / 0 | same refusal |

`__builtin_classify_type` is a GCC type-classification extension, not a C23
library or language operation. These rows also combine bit-fields, packed
records, aggregate copies, and floating assignments. A C23 semantics cannot
replace the builtin with a guessed integer classification or use the compiler's
extension result as a standard value. The strict profile therefore keeps the
refusal and retains these rows as a future GNU-extension battery.

No semantic change or survey flip is claimed. Any future GNU-mode admission
must specify the extension's classification table and interaction with parser
record and bit-field identities separately from C23.
