# `always_comb` default override with a clocked consumer

This source-shaped wall combines a mandatory `always_comb` time-zero activation with a `posedge` consumer of its output. IEEE 1800-2023 §§4.7 and 9.2.2.2.2 leave the startup ordering open. Canonical E refused it with `Event:time-zero` until issue 13 (2026-11-30); it now loads the design: a run starts at `CoreMemDesign.startState`, where no input changes at time zero, so that race does not arise; the default-override write is recorded as the open schedule obligation `Schedule:preemptive` (`nxt`), status "not established" (owner ruling 2026-11-29: a scheduling race is a proof obligation plus a loud status, never a load-time refusal).

`check.py` runs the `load_design_sv2` receipt (`agree.lean`) and the same three rows from Icarus Verilog 13.0 and Xcelium 24.03-s004. Both simulators report `q=x`, `q=x`, and `q=0` for the initial, first-edge, and enabled-edge rows.
