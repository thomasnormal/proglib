# Current-tip C1 replay

This receipt was run from public master `1fe24faf15e5b824412017a791aa92f53c3350a3`
on 2026-12-09 after the live wall endpoint was recorded. The current
`c-torture-run` build passed 42/42 through the 24 GiB cgroup gate. The approved
pinned 300-file C1 replay produced the same counts as the endpoint survey.

| verdict | files |
| --- | ---: |
| passed | 228 |
| refused-unsupported | 24 |
| refused-ub | 11 |
| refused-libc | 3 |
| not-ingested | 2 |
| not-parsed | 31 |
| oracle-tests-compiler | 1 |

No row changed verdict relative to the 2026-12-09 endpoint. The replay has zero
DIVERGE and zero runner errors. No new semantic construct is selected from this
sample without a refreshed corpus pin or a lead decision.
