# Input edge at time zero beside always_comb

The first environment row drives `clk` from x to 1 while the mandatory
`always_comb` startup activation is pending. IEEE 1800-2023 §§4.7 and
9.2.2.2.2 leave that active-region ordering open. Canonical E refused the
source-shaped design with `Event:time-zero` until issue 13 (2026-11-30); it now
loads it, and the refusal's condition is kept as a coarse schedule detector,
`Schedule:input-edge` (`clk`), beside the §4.7 preemption detector
`Schedule:preemptive` (`nxt`); the status is "not established".

This receipt's `check.py` drives `clk` from x to 1 AT time zero, the stimulus
the refusal was about.  A canonical-E run never moves an input at time zero (it
starts at `CoreMemDesign.startState`), so canonical E claims nothing about this
stimulus; the testbench records only what the simulators do with it.  Icarus
produces `10`, `10`, `10`; Xcelium reports its startup result separately because
this row is a known simulator startup divergence.  `check.py` prints the
version each simulator reports.  Canonical E's own rows (row protocol, both
simulators) are `issue13_time_zero_input_comb_e` in harness/sv/cases2.json.
