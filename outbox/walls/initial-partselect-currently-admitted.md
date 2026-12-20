# Initial part-select is currently admitted

Date: 2026-12-20

The neutral source `initial_partselect.sv` assigns `y = a[3:0]` in an
`initial` process.  The approved Slang symbolic extractor accepts the source
and the ordinary refusal census reports:

```
{"refusals": 0, "stage": "summary"}
```

Canonical E admits the source and reports no schedule obligation.  Because
the initial process runs before the row protocol drives input `a`, its output
is unknown for every row:

```
PORT a in 8 unsigned
PORT y out 4 unsigned
CYCLE 0 y=xxxx
CYCLE 1 y=xxxx
CYCLE 2 y=xxxx
CYCLE 3 y=xxxx
```

The source is legal under IEEE 1800-2023 §11.5.1.  Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004
(`xrun(64) 24.03-s004`) both accepted the unmodified source and agreed with
the initial-state timing.  After recording the initial value, the four-state
rows were identical on both tools:

```
initial a=xxxxxxxx y=xxxx
zero a=00000000 y=xxxx
ones a=11111111 y=xxxx
x a=xxxxxxxx y=xxxx
z a=zzzzzzzz y=xxxx
```

The older `initial: unsupported expression 'PartSel:base'` wall is stale on
the current ordinary route.  This receipt makes no claim about dynamic or
non-signal part-select bases.
