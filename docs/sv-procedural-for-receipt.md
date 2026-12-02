# Procedural `for` loop receipt

The generic procedural-loop fixtures are admitted through the ordinary
canonical-E route. `for_loop.sv` shifts a fixed unpacked register array in an
edge process. `timed_event_loop.sv` scans an input vector in an `always @*`
body and assigns the last selected index. The parameterized `comb_for_loop_e`
fixture also passes at both recorded parameter points.

The source-shaped loop nodes retain their initialization, condition, step,
and body under IEEE 1800-2023 §§9.2.2.1, 9.2.2.4, and 12.7. The current
receipts contain eight rows for each generic fixture, and sixteen rows for the
parameterized combinational fixture. E agrees with Icarus Verilog 13.0 and
Xcelium Verilog 24.03-s004, including reset and x/z inputs.

This closes the generic procedural-`for` wall in the ls-sv3 queue. No
REAL-BLOCKS count transition is claimed because these fixtures were already
admitted at the current public head.
