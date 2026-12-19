# W8 primitive-startup containment

The two source-order twins write a primitive input from a time-zero `initial`
process. IEEE 1800-2023 §§4.4-4.7 and 28 govern that primitive input update.
Canonical E refuses this first wall with `Primitive:initial-input`, before the
derived-edge startup queue can be reached.

Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on the observable startup
rows. `q` is `x` before the time-zero NBA and `1` after the first time slot.
