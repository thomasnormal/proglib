# Real-C wall census status

The pinned `gcc.c-torture/execute` sample contains 300 files. The committed
census in `docs/c-wall-census.json` and `docs/c-wall-census.md` measured 229
`MATCH`, 23 refused-unsupported, 11 refused-UB, 3 refused-libc, 2
not-ingested, 31 frontend rejections, and 1 oracle-tests-compiler row.

The leading static wall is `type-layout` with 91 sole files and 153 files
present. The leading dynamic first refusals are frontend with 31 sole files,
undefined behavior with 11, and unsequenced effects with 7. These counts are
from the pinned manifest and the extractor/model run recorded at
`2026-12-03T16:34:18Z`.
