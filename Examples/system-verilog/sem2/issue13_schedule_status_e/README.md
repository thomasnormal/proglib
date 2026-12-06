# Issue 13: schedule obligations instead of a load-time refusal

`staged.sv` is the reporter's module (GitHub issue 13): an `always_comb` writes
a private intermediate `t`, then the shared signal `u` once; a flop samples
`u`. Canonical E refused it, first with `Event:time-zero` (an input edge beside
the `always_comb` time-zero activation) and behind that with
`Schedule:preemptive` (a reactive process with two or more blocking writes, one
of them read by another process).

Owner ruling 2026-11-29: a scheduling race is a proof obligation plus a loud
status, never a load-time refusal. Canonical E (`X.e`) now loads these designs.
The input-edge time-zero race itself does not arise in a run: a run starts at
`CoreMemDesign.startState`, time zero with every input still x (the time-zero
region run to quiescence: every `always_comb` runs, the continuous assignments
settle, and updates re-activate their readers until nothing changes), then each
edge input driven to its inactive level in its own later action.  Round 5
(2026-12-03): `CoreMemDesign.scheduleObligations` comes from one definition: over
the executor's own process list, every pair of processes that can be pending in
one region of one step of the stimulus contract, one writing what the other reads
or writes, is an obligation unless an exemption shows the order does not matter
(E1: orders the standard fixes; E2: stateless acyclic cones with no process with
memory observing them; E3: never in one round).  The earlier kind names are
labels of the pairs.  The current-master classifier retains one
`Schedule:cross-step` obligation on `u` for each design. `CoreMemDesign.scheduleStatus`
says "not established" for every design and counts that obligation. `../issue13_battery/`
holds the schedule battery.
`runner_ecanon` prints it as `STATUS` and `OBLIGATION` lines, and
`diff_test2.py --backend ecanon` never counts a canonical-E row as verified: a
matching row is a MATCH of the executor's order. The pre-change instantiation is
retained as `PDesign.instantiateCoreMemFromRefusing`;
`PDesign.instantiateCoreMemFrom_eq_or_gated` proves the new instantiation
equals it except where it refused at one of the gated scheduling checks. The `run2`
route's own preemption-profile refusal is unchanged.

| design | shape | obligations | q, rows 0-4 |
|---|---|---|---|
| `staged` | `t = a ^ b; u = ~t;` | `Schedule:cross-step u` | 1 0 0 1 x |
| `s2_exposed` | `t = a ^ b; u = a; u = ~t;` | `Schedule:cross-step u` | 1 0 0 1 x |
| `s3_default` | `u = 1; if (a ^ b) u = 0;` | `Schedule:cross-step u` | 1 0 0 1 1 |
| `s4_assign` | two continuous assignments | `Schedule:cross-step u` | 1 0 0 1 x |
| `s5_local` | `t` declared in the block | `Schedule:cross-step u` | 1 0 0 1 x |

Rows (a, b) = 00, 01, 10, 11, x0, clock `clk`, row protocol: data inputs, settle,
clock edge, sample. Icarus Verilog 13.0 (devel) (s20250103-64-gdad78d525) and
Xcelium 26.09-s001 give the values in the table; `agree.lean` pins canonical E's
rows to them. Agreement on these rows is not a schedule-independence claim:
the status of every design here is "not established".

## Legacy command boundary

`harness/sv/runner.lean` remains the documented `sv-0.1` M0 entry point. When
that command receives an `sv-0.2` envelope, it delegates to
`harness/sv/runner_ecanon.lean`, so the legacy command no longer rejects the
reporter's staged design. `harness/sv/test_legacy_runner.py` exercises this
route and checks the canonical status, schedule obligation, and first cycle.
