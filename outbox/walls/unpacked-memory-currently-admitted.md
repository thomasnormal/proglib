# Unpacked-memory wall is currently admitted

Date: 2026-12-20

The clean-room receipt `setA/wall_unpacked_memory.receipt.txt` records an older
`UnpackedDecl:memory` refusal for `wall_unpacked_memory.sv`. On the current
lane head, that boundary is stale. The approved Slang extractor regenerated the
envelope, and the ordinary route census returned `{"refusals": 0,
"stage": "summary"}`.

The source is unchanged and exercises a fixed four-element unpacked storage
with a clocked read-before-write process. Canonical E loaded it and reported
schedule independence with no obligation. Its seven cycles were:

```
CYCLE 0 data_out=xxxxxxxx
CYCLE 1 data_out=00000000
CYCLE 2 data_out=xxxxxxxx
CYCLE 3 data_out=xxxxxxxx
CYCLE 4 data_out=xxxxxxxx
CYCLE 5 data_out=00000001
CYCLE 6 data_out=xxxxxxxx
```

The rows cover known addresses, x and z addresses, and x and z data. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agreed on all
seven rows:

```
known0 addr=00 data=00000000 out=xxxxxxxx
known1 addr=00 data=00000001 out=00000000
alt    addr=01 data=10101010 out=xxxxxxxx
xaddr  addr=x0 data=11110000 out=xxxxxxxx
zaddr  addr=zz data=00001111 out=xxxxxxxx
xdata  addr=00 data=xxxxxxxx out=00000001
zdata  addr=00 data=zzzzzzzz out=xxxxxxxx
```

No loader change is needed for this fixture on the current route. The old
receipt should be treated as superseded by this current-head measurement.
