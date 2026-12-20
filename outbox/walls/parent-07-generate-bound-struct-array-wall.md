# Generate-bound, cast, and packed-struct-array wall

Date: 2026-12-20

The neutral source `parent_07_own_gen_bound_cast_and_struct_arr.sv` has a
parameter-sized packed range, an explicit constant cast, a packed-struct array,
and a `genvar` loop bound derived from the unsigned parameter. The approved
Slang extractor succeeds and preserves the source-shaped declarations. The
ordinary route refuses before instantiation with these exact census results:

```
{"construct":"VariableSymbol:type","function":"PDesign.instantiate","message":"sh_arr","stage":"ordinary"}
{"construct":"Instantiation:E:unsupported","function":"PDesign.instantiateE2","message":"genvar 'k' of generate block 'g_k' is unbound","stage":"ordinary"}
```

This is an admission wall under IEEE 1800-2023 §§6.24.1 (sized casts), 7.2.1
(packed structures), and 27.4 (generate blocks). The parameter-dependent range
and cast remain source-shaped in the envelope, but canonical E cannot bind the
packed struct-array declaration or the generate variable, so no canonical
output is claimed.

Both pinned simulators accepted the unmodified source at `RS=2`. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 produced the
same rows for known, x, and z inputs:

```
ROW known0 i_v=000 o_y=00
ROW ones   i_v=111 o_y=00
ROW x      i_v=0x0 o_y=x0
ROW z      i_v=z00 o_y=xx
```

The next implementation step is to bind packed aggregate declarations and
source-shaped generate variables after parameter elaboration, then rerun these
rows without unrolling the generate loop.
