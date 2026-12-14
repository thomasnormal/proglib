# Zero-parameter surface-fuel timeout

This neutral wall exercises a zero-parameter module with a nested generate-for
loop containing 144 generated assignments, under IEEE 1800-2023 §27.4. The
approved Slang envelope loads as parser data, but forcing `gen_fuel_0param_demo.e`
on canonical E exceeds the fixed `PDesign.surfaceFuel [] = 68` budget. The
bounded checker records this exact resource refusal as `REPRO_E_TIMEOUT` rather
than treating an incomplete elaboration as a result.

Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on four source rows, including
known, X, and Z values. No canonical execution row is claimed after timeout.
