# Reactive latch scheduling wall

This parser-native source has an `always_comb` driver and an `always_latch`
reader that wake in the same time slot. IEEE 1800-2023 §4.7 leaves the active
region order open. The ordinary scalar-cycle route therefore keeps the exact
`AlwaysLatch` refusal and claims no canonical value for this race.

The clean-room testbench starts with both inputs unknown, then applies six
rows after a settled time-zero activation. Icarus Verilog 13.0 reports
`y=1,1,0,0,1,1`, while Xcelium 24.03-s004 reports `y=1,0,0,1,1,0`.
The disagreement is retained as evidence for the scheduler wall. No
simulator value is adopted by the model.
