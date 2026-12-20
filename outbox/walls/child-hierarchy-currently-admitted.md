# Scalar child hierarchy is currently admitted

Date: 2026-12-20

The neutral source `child_hierarchy.sv` contains a scalar child module and a
named child instance with input and output port connections.  The approved
Slang symbolic extractor accepts the source with `child_hierarchy` as the top.
The ordinary refusal census on the resulting `sv-0.2` envelope reports:

```
{"refusals": 0, "stage": "summary"}
```

Canonical E also admits the source.  Its current-head run reports no schedule
obligation, a one-bit unsigned input `a`, a one-bit unsigned output `y`, and
these four rows:

```
CYCLE 0 y=0
CYCLE 1 y=1
CYCLE 2 y=x
CYCLE 3 y=z
```

The source is legal under IEEE 1800-2023 §§23.3 and 23.4.  Icarus Verilog
13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004
(`xrun(64) 24.03-s004`) both accepted the unmodified source and the same
four-state testbench.  Their rows were identical:

```
zero a=0 y=0
one a=1 y=1
x a=x y=x
z a=z y=z
```

The older clean-room receipt described a child-port metadata refusal.  That
refusal is stale at the current head.  This receipt supersedes it and makes no
claim about recursive hierarchy or unpacked-array storage.
