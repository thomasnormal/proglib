# Level-sensitive latch admission timeout wall

Date: 2026-12-20

The neutral source `setA/wall_always_latch.sv` is a legal `always_latch`
process under IEEE 1800-2023 §9.2.2.2. The approved Slang extractor accepted
it and regenerated the envelope. The ordinary `refusal_census.py ordinary`
probe did not complete within 20 seconds, and a direct ordinary census was
bounded without producing a result under the shared-load gate. The clean-room
receipt for this family identifies the expected source-shaped boundary as an
`AlwaysLatch` process outside the scalar cycle tier, but this item makes no
current canonical-E refusal or value claim from the timed-out probe.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) accepted the unmodified source
and produced these rows:

```
ROW disabled0 enable=0 data=0 out=x
ROW disabled1 enable=0 data=1 out=x
ROW enabled1 enable=1 data=1 out=1
ROW enabled0 enable=1 data=0 out=0
ROW xenable enable=x data=1 out=0
ROW zenable enable=z data=0 out=0
```

Pinned Xcelium 24.03-s004 printed its own version and compiled the source and
testbench, but did not reach simulation before the bounded 75-second probe
ended while writing the initial snapshot. No Xcelium runtime row or simulator
agreement is claimed.
