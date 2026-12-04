# Public C++ front-door summary, 2026-12-04

The public C++23 front door is measured through source-derived rows and the
C-manifest cross-language replay. All native rows use Clang 21.1.8 at O0/O2
and ASan+UBSan. A row is a MATCH only when the shared model and native result
agree. Refusals and extraction boundaries remain explicit.

| measurement | result |
| --- | --- |
| C manifest accepted as C++23 | 303 / 369 compilable inputs |
| C/C++ shared model/native matches | 68 |
| wall batteries | 49 rows: 15 MATCH, 33 REFUSE, 1 EXTRACT |
| object/member wall | 7 rows: 1 MATCH, 6 REFUSE |
| expression wall | 4 rows: 4 REFUSE |
| array/pointer wall | 5 rows: 4 MATCH, 1 REFUSE |
| explicit-cast wall | 5 rows: 5 REFUSE |
| constructor-initializer wall | 4 rows: 4 REFUSE |
| default-member-initializer wall | 1 EXTRACT refusal |
| static-storage wall | 4 rows: 3 MATCH, 1 REFUSE |
| attribute wall | 6 rows: 2 MATCH, 4 REFUSE |
| function-pointer wall | 4 rows: 1 MATCH, 3 REFUSE |
| two-dimensional-array wall | 5 rows: 4 MATCH, 1 REFUSE |
| temporary-materialization wall | 4 rows: 4 REFUSE |
| constexpr/sizeof rows | 2 loud refusals |
| bool/enum front door | 2 / 2 MATCH |
| call front door | 0 / 2 MATCH, 2 refusals |
| signature front door | 1 / 10 MATCH, 9 refusals |
| reference front door | 3 loud refusals |
| namespace front door | 1 loud refusal |

The native profile agrees on every source-derived wall row. The C++ tier still
has no admitted execution runner, so these rows establish front-door loading
and refusal boundaries only. No C++ oracle result or theorem claim is made by
this summary.
