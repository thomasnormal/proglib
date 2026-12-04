# C3 source-derived battery

`harness/c3_battery.json` registers all 76 gcc `c23-run` rows from the pinned
C survey. Every row retains its source path and SHA-256, the generic C23
`dg-do run` clause, and the measured public survey baseline. The frozen survey
does not contain native stdout or exit receipts for these rows, so the manifest
states that no oracle result is claimed.

The baseline is 10 `passed`, 34 `not-parsed`, 30 `refused-unsupported`, 1
`refused-ub`, and 1 `refused-libc`. The survey source is commit `a2357ed50`,
measured at `2026-11-27T12:12:00Z`.

The C3 rows are tests-only evidence for the next C battery. A differential
replay needs the pinned external gcc c23-run checkout and a native receipt
before it can claim MATCH, REFUSE, or DIVERGE.
