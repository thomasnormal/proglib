# Live integer-to-pointer cast wall price

The pinned C1 survey has three sole first refusals for isolated non-null
integer-to-pointer casts. All unchanged rows compile and run under Clang 21.1.8
C23 and GCC C2x at `-O0` and `-O2` with exit status zero. Clang ASan plus UBSan
also exits zero without a diagnostic.

| source | sha256 | native Clang/GCC O0/O2 | model |
| --- | --- | --- | --- |
| `20000622-1.c` | `6205380b86f91172e9e941c846cc3f33c0e16affe937b04804bb497aad19ed96` | 0 / 0 / 0 / 0 | refusal: isolated non-null integer-to-pointer cast |
| `20010329-1.c` | `2ceea77f27478e0417a31cf60b446e25b59d4e826a265a97088f22936bb30560` | 0 / 0 / 0 / 0 | same refusal |
| `20021010-2.c` | `db712e8a4916d3e933ef6add4db64c1a0e3808452897a5156ffdffdf105d5574` | 0 / 0 / 0 / 0 | same refusal |

C23 §6.3.2.3 permits integer-to-pointer conversion, but the result is
implementation-defined, might not be correctly aligned, and might not point to
an entity. The lane's PNVI-ae profile requires an exposure and recovery path
before a non-null integer-derived pointer can be used. The pinned compilers'
behaviour is evidence about their target ABI, not a portable C value. The model
therefore refuses at the cast boundary and does not infer a pointer from the
native address spelling.

No semantic change or survey flip is claimed. A future admission requires a
profile-bound pointer representation, exposure/recovery evidence, alignment and
provenance checks, and rows for values that recover and values that do not.
