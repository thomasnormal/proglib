# C++ static-object storage wall

This source-derived battery prices local static storage in the shared C++23
front door. Each unchanged source was compiled with pinned Clang 21.1.8 at
`-O0`, `-O2`, and ASan+UBSan. The native runs agreed for all four rows.

| row | construct | front-door result |
| --- | --- | --- |
| `local-static-initialized` | block-scope static scalar with an initializer | MATCH |
| `local-static-zero-initialized` | block-scope static scalar with implicit zero initialization | MATCH |
| `local-static-const` | block-scope static const scalar | MATCH |
| `local-static-array` | block-scope static aggregate with an initializer | REFUSE, `C++ dynamic local static initialization is not converted` |

The measured battery is `3/4 MATCH` and `1 REFUSE`. The refusal is the
parser-native boundary for a static aggregate initializer. No C++ semantic
definition or theorem changed, and no C++ oracle result is claimed beyond the
native agreement checks above.
