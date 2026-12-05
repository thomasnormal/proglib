# Public C++ front-door measurement, 2026-12-04

The current public-master C manifest contains 371 rows. The C++23 front-door
replay accepted 303 of 369 compilable inputs and found 69 rows where the C and
C++ envelopes produced the same model value and the native C++ return matched.
Two rows were excluded from the C++ acceptance denominator because the native
C++ profile rejected them before extraction.

The run used Clang 21.1.8 at O0, the shared C++23 extractor, and the shared
`c-torture-run` executable. Native sanitizer disagreement and model/native
mismatch rows remain refusals or non-common rows. No C++ oracle result is
claimed for rows whose native build or run did not produce the required
comparison.

The source-derived front-door families remain measured separately. Bool and
enum rows are 2/2 MATCH, calls are 0/2 MATCH with 2 refusals, signatures are
1/10 MATCH with 9 refusals, references are 3 loud refusals, and namespace is 1
loud refusal. The wall batteries contain 53 rows with 18 MATCH, 34 REFUSE, and
1 EXTRACT refusal, with native O0/O2/ASan+UBSan agreement. The battery
breakdown is object/member 1/7 MATCH, expression 0/4, array/pointer 4/5,
explicit casts 0/5, constructor initializers 0/4, default-member initialization
1 EXTRACT, static storage 3/4, attributes 2/6, function pointers 1/4, and
two-dimensional arrays 4/5, temporary materialization 0/4, and class-field
access 3/4.
