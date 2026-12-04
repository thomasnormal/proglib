# C++ attribute wall

This source-derived battery prices statement and declaration attributes in the
shared C++23 front door. Each unchanged source compiled with pinned Clang
21.1.8 at `-O0`, `-O2`, and ASan+UBSan. Native runs agreed for every row.

| rows | construct | front-door result |
| --- | --- | --- |
| `likely-statement`, `unlikely-statement` | standard statement attributes | MATCH, 2/2 |
| `gnu-unused-declaration`, `maybe-unused-declaration`, `aligned-declaration`, `gnu-namespace-attribute` | declaration attributes outside the admitted subset | REFUSE, `out of tier: Unsupported`, 4/4 |

The measured battery is `2/6 MATCH` and `4/6 REFUSE`. No C++ semantic
definition or theorem changed, and no C++ oracle result is claimed beyond the
native agreement checks above.
