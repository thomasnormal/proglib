# Parameterized unpacked memory in an asynchronous-reset edge process

This receipt uses the parser-native source and envelope in
`Examples/system-verilog/seq_mem/async_mem_fifo.sv`. The design has a
parameter-sized unpacked `logic [W-1:0] mem [N]`, writes `mem[0]` in an
asynchronous-reset `always_ff`, and continuously reads that cell to `q`.

`check.py` regenerates the envelope byte-for-byte, runs the canonical-E
`CoreMemExec` route at `W=8, N=4`, and compares nine rows covering reset,
held memory, known data, and x/z data against Icarus Verilog 13.0 and Xcelium
24.03-s004.

The companion `w4_refusal.py` records the narrower `W=4,N=2` point separately.
Canonical E refuses it with `Resize:target-narrower-than-expression`, while
both pinned simulators execute the same nine rows. No value is selected for E
at that point, and the W=8 admission is not generalized to it.
