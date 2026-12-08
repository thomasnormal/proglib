# Full-build CI gate design

## Problem

The fast workflow can be successful while the scheduled long workflow is
red. The current long workflow has a 60-minute SV smoke step followed by a
240-minute library build. The library build has been terminated with exit 143
after reaching its time limit, and the resulting red status is easy to miss
when only the per-push fast workflow is watched.

The gate must make a red or incomplete full build visible on the commit that
introduced it. A timeout, cancelled job, missing phase result, or known-red
phase that has not been deliberately reclassified must not produce a passing
aggregate status.

## Options

The estimates are runner minutes per commit. They are planning estimates until
the first two weeks of measurements provide p50 and p95 values.

| option | mechanism | estimated runner cost | effect |
|---|---|---:|---|
| Per-push smoke | Run the 23 cached-toolchain smoke targets on every push, before fast phases, and make the smoke result required | 8–20 | Finds missing Lean modules within minutes and blocks a green commit before the long job runs |
| Required full-build status | Publish one check whose conclusion is success only after every long phase is terminal and green. Require that check on `master` | 0–2 extra | Makes a timeout, cancellation, or missing result visible even when another workflow is green |
| Scheduled issue and status | On each scheduled run, open or update one issue for a red aggregate and set the aggregate check to failure. Close it only after a green run | 1–3 extra | Preserves a durable owner-visible record and prevents a red scheduled run from disappearing |
| Split the library build | Divide the current lake build into independent cached jobs by target family, then add a required aggregation job | 180–300 total, 60–120 elapsed with parallelism | Avoids one 240-minute process being killed as a unit and identifies the failing family directly |
| Shorter sequential jobs | Keep one worker per job, but split the current 240-minute build into bounded jobs below the runner limit | 180–300 total, 180–240 elapsed | Reduces exit-143 risk while retaining simple resource limits |

The required-status option is the minimum control. The per-push smoke catches
toolchain and import regressions early. Splitting the library build addresses
the current timeout failure. The issue automation is an observability layer,
not a replacement for a required status.

## Proposed gate

1. Add the cached-toolchain smoke result as a required per-push check.
2. Make a single aggregate check required on `master`. It consumes the phase
   table, requires a result for every selected phase, and fails on red,
   timeout, cancellation, or missing results.
3. Split the library build into bounded target-family jobs. Each job uploads
   its phase result even when it fails. The aggregate check reports the first
   failing target and links its log.
4. Have the scheduled workflow open or update one issue when the aggregate is
   red, including the commit, phase, first failing target, exit code, and
   elapsed time. The next green aggregate closes that issue.

The implementation must preserve the existing known-red ledger as an input to
the phase table. A known red is visible in the aggregate summary and cannot
turn the aggregate green by itself. Removing a known-red entry remains an
explicit, reviewed change.

## Acceptance measurements

The first implementation should record runner minutes and elapsed time for
ten pushes and four scheduled runs. It is accepted when a deliberately failed
smoke target, a timed-out library target, a cancelled phase, and a missing
phase result each produce a failing aggregate status on the corresponding
commit, while a complete green run produces success. The issue is updated on
each scheduled failure and closed only by a later complete green run.
