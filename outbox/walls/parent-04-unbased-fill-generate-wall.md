# Child unbased fill and parent generate wall

Date: 2026-12-20

The neutral source `parent_04_child_unbased_fill_and_packed_struct_arr.sv`
uses an unbased-unsized `'0` in a child localparam, a packed struct aggregate,
and a parent generate loop over a packed-struct array. The approved Slang
extractor succeeds. The current ordinary route refuses at canonical
instantiation with

```
{"construct":"Instantiation:E:unsupported","function":"PDesign.instantiateE2","message":"genvar 'r' of generate block 'g_r' is unbound","stage":"ordinary"}
```

This is an admission wall under IEEE 1800-2023 §§5.7.1 (unbased-unsized
literals), 7.2.1 (packed structures), and 27.4 (generate blocks). No canonical
output is claimed while the source-shaped generate variable is unbound.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) rejects the faithful
assignment-pattern source with a syntax error at the child aggregate assignment.
Xcelium 24.03-s004 accepts and runs the unmodified source at its default child
limit, producing

```
ROW known0 i_a=00 o_v=0
ROW ones   i_a=11 o_v=0
ROW x      i_a=0x o_v=x
ROW z      i_a=z0 o_v=x
```

The next implementation step is source-shaped binding of generate variables
and packed aggregate declarations, then rerunning these rows. Icarus has no
runtime value rows for this syntax-refused source.
