# C1 v2 public-master comparison after plugin rebuild

The 342-row standing battery was run against current public master `b9f670d06`
and the held tip `6a2ae699e` using Clang 21.1.8, GCC 11.5.0, and plugins
rebuilt from each tree with the lane-owned Clang/LLVM prefix.

| tree | MATCH | REFUSE | EXTRACT | DIVERGE | ORACLE |
| --- | ---: | ---: | ---: | ---: | ---: |
| public master | 36 | 76 | 53 | 168 | 9 |
| held tip | 192 | 41 | 65 | 35 | 9 |

The row-by-row transition counts are

| master → held | rows |
| --- | ---: |
| DIVERGE → DIVERGE | 21 |
| DIVERGE → EXTRACT | 22 |
| DIVERGE → MATCH | 125 |
| EXTRACT → EXTRACT | 27 |
| EXTRACT → MATCH | 25 |
| EXTRACT → REFUSE | 1 |
| MATCH → MATCH | 36 |
| ORACLE → ORACLE | 9 |
| REFUSE → DIVERGE | 14 |
| REFUSE → EXTRACT | 16 |
| REFUSE → MATCH | 6 |
| REFUSE → REFUSE | 40 |

All 36 public-master MATCH rows remain MATCH on the held tip. The held tip
therefore has zero public-master right-to-non-MATCH transitions in this
comparison. It has 156 non-MATCH-to-MATCH transitions.

The nine ORACLE rows remain ORACLE. No oracle result is claimed for them.
