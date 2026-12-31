# Flat packed-select mapping

IEEE 1800-2023 §§7.4.6 and 11.5.1 require packed element and indexed part-select positions to be mapped from the declared range before scaling by element width. The source exercises the mapping directly.

- Lines 8-12 declare an ascending `[0:7]` vector, descending `[7:0]` vector, nonzero-lower-bound `[3:10]` vector, and mixed-direction two-dimensional packed vector `[0:1][3:0]`.
- Lines 23-29 read both `index +: 4` and `index -: 4` on the ascending and descending vectors, read the nonzero-bound vector, and read a member of the mixed-direction array.
- Lines 30-31 perform a run-time indexed write with `write_result[index +: 4] = 4'b1010`.
- The checker drives indices 0, 1, 6, 7, 15, and `x001`, covering partly and fully out-of-range windows on both sides and an unknown index.

For `asc=desc=nonzero=10110010` and `mixed=11001010`, Icarus 13.0 prints these rows.

```
ROW i=0  ap=1011 am=xxx1 dp=0010 dm=0xxx mix=1100 np=xxx1 nm=xxxx wr=10111010
ROW i=1  ap=0110 am=xx10 dp=1001 dm=10xx mix=x110 np=xx10 nm=xxxx wr=10110100
ROW i=6  ap=10xx am=1001 dp=xx10 dm=0110 mix=xxxx np=1001 nm=1011 wr=10110010
ROW i=7  ap=0xxx am=0010 dp=xxx1 dm=1011 mix=xxxx np=0010 nm=0110 wr=00110010
ROW i=15 ap=xxxx am=xxxx dp=xxxx dm=xxxx mix=xxxx np=xxxx nm=xxxx wr=10110010
ROW i=x  ap=xxxx am=xxxx dp=xxxx dm=xxxx mix=xxxx np=xxxx nm=xxxx wr=10110010
```

Xcelium 26.09-s001 agrees on in-range reads and writes. For an overhanging indexed read it returns whole `x`, while Icarus returns the in-range bits plus `x`. At index 7 the overhanging write is also left unchanged by Xcelium, while Icarus changes only the in-range bits. IEEE 1800-2023 §11.5.1 requires the partial-overhang behavior represented by the Icarus column. These simulator disagreements are recorded, not hidden.

The loader envelope is generated from this exact source. The packet's extractor rows check the shared flat-offset path for ascending, descending, nonzero-bound, mixed-direction, out-of-range, and write cases.
