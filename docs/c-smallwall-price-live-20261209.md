# Live small C wall prices

The next four single-row walls all have native results under Clang 21.1.8 and
GCC at C23/C2x `-O0` and `-O2`, but each is outside the strict profile's current
semantic boundary.

| source | sha256 | wall | native exits |
| --- | --- | --- | --- |
| `20020411-1.c` | `fffe831c2eba4bc557ea7c8d048dcd56f5b6ad0cdb49f9b90ac4aa7cfd8e03d8` | `_Complex double` layout/value model | 0 / 0 / 0 / 0 |
| `20011121-1.c` | `2216e36dd34685972bc71aa1218499a28434b729114eac78a0a17f02fa527c64` | pointer-to-integer cast used as `sizeof`/offset | 0 / 0 / 0 / 0 |
| `20040411-1.c` | `33154d781272908eb8c8a87e8f9b98c4f61a102e0585ae584f2dcd5e84bad109` | VLA `sizeof` lacks parser-native type evidence | 0 / 0 / 0 / 0 |
| `20030910-1.c` | `f6ee2a7f1e037fc1e63bc9cbbc4220f10c7eae971bcb4b56cffd9706deaf72a7` | GNU `__real` lvalue extension | 0 / 0 / 0 / 0 |

The native values are not semantic admissions. Complex values, pointer
representation arithmetic, VLA type evidence, and GNU real-part lvalues each
require their own parser-node semantics and profile clauses. No semantic change
or survey flip is claimed.
