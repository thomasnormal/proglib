# Nested generate expansion fuel wall

Date: 2026-12-20

The neutral source `surface_fuel_0param.sv` has a 144-bit input and output and
nested generate-for loops with 2 outer iterations and 72 inner iterations. It
is a legal source-shaped generate expansion under IEEE 1800-2023 §27.4.

The approved Slang extractor regenerated the envelope successfully. On the
ordinary route, `python3 harness/sv/refusal_census.py ordinary` reports

```
{"construct":"Instantiation:E:timeout","function":"PDesign.instantiateE2","line":null,"message":"generate expansion fuel exhausted","stage":"ordinary"}
```

This is the ordinary route's bounded `surfaceFuel [] = 68` admission boundary.
The canonical runner with its explicit default iteration fuel of 4096 can
instantiate the same envelope and returns the input unchanged on six rows,
which confirms the source's intended behavior but does not remove the ordinary
route timeout. No canonical ordinary-route output is claimed for the exhausted
68-fuel run.

Both pinned simulators accepted the unmodified source and agreed on these rows.
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004
(`xrun(64) 24.03-s004`) each returned `o_y = i_a` for `known0`, `ones`,
`alt_a=10...10`, `alt_b=01...01`, `x`, and `z`, including all 144 bits.

The wall is a bounded generate-expansion admission timeout. The next
implementation step is to preserve the source-shaped nested generate structure
while making the ordinary-route fuel policy scale with the concrete expansion,
then rerun the six four-state rows.
