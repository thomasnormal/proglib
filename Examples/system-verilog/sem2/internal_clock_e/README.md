# Internal clock source wall

The source derives `generated_clock` from an input and clocks an edge process
from it. The ordinary `Design2`/run2 loader keeps the exact `Clock:source`
refusal because that view has one implicit top-level cycle edge. Canonical E is
the definition: direct `PDesign.instantiateE2` execution detects the generated
edge in the same slot and produces `result = x,1,1,1,0` for enable
0/1/x/z/1. This follows IEEE 1800-2023 §§4.4 and 9.4.2; hardware clock-gating
and metastability remain outside the model. Icarus Verilog 13.0 and Xcelium
24.03-s004 match these five rows. Since issue 13 the design loads on canonical E
(it was a load-time refusal in between).  `generated_clock` is written by an
always_comb, which runs at time zero after every always procedure has started
(IEEE 1800-2023 §9.2.2.2), so its time-zero update is an event the flop sees;
canonical E runs it that way and lists no detector (status "not established:
no detector fired").  The cases2.json row `internal_clock_e` compares canonical
E with both simulators (Icarus Verilog 13.0, Xcelium 26.09-s001: MATCH).
