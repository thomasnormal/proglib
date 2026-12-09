# Live C type-layout wall price

This price uses the pinned C1 300-file run at manifest revision
`9e54d865af9361413b9c84e11dddfe652cb4ca81`, measured from public master
`c6444d319` on 2026-12-09.

The static `type-layout` wall is present in 153 envelopes and is the only
static wall in 91. Its current dynamic classification is:

| dynamic result among the 91 sole static rows | files |
| --- | ---: |
| MATCH | 77 |
| refused-unsupported for another named construct | 11 |
| not-ingested | 2 |
| refused-UB | 1 |

The 77 matching rows include parser-native `RecordLayout` observations and
aggregate member, array, union, initializer, pointer, and static-storage uses.
They do not justify another aggregate/layout implementation patch. The 11
unsupported rows are first refused for external-object linkage, indeterminate
reads, unsequenced effects, statement expressions, long-double literals,
`__real`, VLA `sizeof`, and a skipped initialized declaration. The two
not-ingested rows are the `20040705-1.c` and `20040705-2.c` envelope span
failures. The one UB row is `20000910-1.c`.

The live dynamic ranking therefore chooses `unsequenced-effects`, with seven
sole first refusals, before any type-layout recut. The layout route remains a
parser-native boundary for future rows that are genuinely refused by the
model. This artifact claims no survey flip and no new semantic admission.
