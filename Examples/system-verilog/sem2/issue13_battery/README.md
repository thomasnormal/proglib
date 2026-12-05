# Issue 13: the canonical-E schedule battery

Small designs aimed at the schedule obligations of canonical E (`X.e`): races the
standard leaves open (IEEE 1800-2023 §4.7) and their deterministic neighbours.
The `a*` and `b*` modules were written for an independent audit of the issue 13
change; the `e*` modules were added with its fourth round, aimed at event sources
driven inside a design (internal clocks through one and two levels of hierarchy,
clocks from gate primitives, from a continuous assignment of a flop output, from a
mux of two inputs, ripple counters) and at gate primitives as readers and writers
of a raced signal.  Each file's first line states what the design tests.

The rows are in `harness/sv/schedule_battery.json` and run with

    python3 harness/sv/diff_test2.py --cases harness/sv/schedule_battery.json --backend ecanon

* an ordinary row matches the simulators (a MATCH of the executor's order; the
  schedule is not established);
* a race row (`schedule_race`) pins the obligations that name the race's pair
  (round 5: one obligation per open-order pair of processes; its label is
  computed from the pair's shape), and the executor's trace; a simulator that takes another order the standard
  allows is printed `OPEN RACE` and is neither a match nor a failure;
* a refusal row is loud.

One audit design is not a row: `a39_gw_long_chain` (a clock through a 12-level
recursive instance chain), which Icarus Verilog 13.0 cannot elaborate.

An empty obligation list is not proof of race-freedom: no theorem yet proves
schedule independence for any design.
