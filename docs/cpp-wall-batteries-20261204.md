# C++ wall batteries, 2026-12-04

The source-derived C++23 wall batteries were replayed against the shared
front door with pinned Clang 21.1.8. Every native O0, O2, and ASan+UBSan run
agreed for its row.

| battery | rows | MATCH | loud REFUSE | loud EXTRACT |
| --- | ---: | ---: | ---: | ---: |
| object/member wall | 7 | 1 | 6 | 0 |
| expression wall | 4 | 0 | 4 | 0 |
| array/pointer wall | 5 | 4 | 1 | 0 |
| explicit-cast wall | 5 | 0 | 5 | 0 |
| constructor-initializer wall | 4 | 0 | 4 | 0 |
| default-member-initializer wall | 1 | 0 | 0 | 1 |
| static-storage wall | 4 | 3 | 1 | 0 |
| attribute wall | 6 | 2 | 4 | 0 |
| function-pointer wall | 4 | 1 | 3 | 0 |
| two-dimensional-array wall | 5 | 4 | 1 | 0 |
| temporary-materialization wall | 4 | 0 | 4 | 0 |
| class-field wall | 4 | 3 | 1 | 0 |
| aggregate-layout wall | 4 | 3 | 0 | 1 |
| reference-next wall | 3 | 0 | 3 | 0 |
| rvalue-reference wall | 3 | 0 | 3 | 0 |
| call wall | 4 | 0 | 4 | 0 |
| overloaded-operator wall | 3 | 0 | 3 | 0 |
| constexpr/type-trait wall | 4 | 1 | 2 | 1 |
| namespace/linkage wall | 6 | 0 | 6 | 0 |
| bool/enum wall | 4 | 2 | 2 | 0 |
| control-flow wall | 4 | 2 | 2 | 0 |
| volatile-access wall | 3 | 2 | 1 | 0 |
| new/delete wall | 3 | 0 | 3 | 0 |
| base-subobject wall | 3 | 0 | 3 | 0 |
| lambda/closure wall | 3 | 0 | 2 | 1 |
| template declaration wall | 3 | 0 | 3 | 0 |
| concepts/requires wall | 3 | 0 | 2 | 1 |
| exception/noexcept wall | 3 | 0 | 3 | 0 |
| destructor/lifetime wall | 4 | 0 | 4 | 0 |
| friend declaration wall | 3 | 0 | 3 | 0 |
| conversion-function wall | 3 | 0 | 3 | 0 |
| designated-initializer wall | 3 | 3 | 0 | 0 |
| bit-field wall | 3 | 2 | 1 | 0 |
| **battery rows** | **125** | **33** | **87** | **5** |

The rows are kept as separate source-derived batteries because they price
different shared-architecture boundaries. The aggregate counts battery rows,
including distinct rows that exercise related storage or object shapes. No C++
semantic definition changed, and no result beyond the native oracle agreement
and front-door verdicts is claimed.

The 2026-12-06 structured-binding wall adds four source-derived rows. The
aggregate and reference bindings are loud REFUSE results, the array binding
is a loud EXTRACT result, and the binding-write row is a loud REFUSE result.
All four native Clang O0, O2, and ASan+UBSan runs agree.
