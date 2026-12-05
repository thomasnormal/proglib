# Legacy event writer race

This clean-room source uses `always @(ar or b or en)` as a multi-write
reactive writer. Its intermediate value can be sampled by a flop on a divided
clock in the same update batch. Canonical E classifies legacy explicit-list
writers as reactive. It refused the source-shaped schedule with
`Schedule:preemptive` under IEEE 1800-2023 §§4.6 and 4.7 until issue 13
(2026-11-30); it now loads the design and records that condition as an open
schedule obligation (status "not established"): the pair of the level writer of
`nxt` and the flop on `div`, both woken in the round the clock's nonblocking updates
of `ar` and `div` open, labelled `Schedule:preemptive` on `nxt` (the flop may sample
the old, the intermediate or the new value).

Icarus Verilog 13.0 and Xcelium Verilog 24.03-s004 agree on the eight receipt
rows `x x`, `x 0`, `x 0`, `0 1`, `0 1`, `0 0`, `0 0`, and `0 1`.
