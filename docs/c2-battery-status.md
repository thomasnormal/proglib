# C2 source-derived battery

The C2 battery is committed in `harness/c2_battery.json` from c-testsuite
revision `5c7275656d751de0e68b2d340a95b5681858ed07`. It has 184 rows, above
the 150-row requirement. Every row carries its source hash, C23 clause, Clang
and GCC O0/O2 observations, sanitizer observation, and either a defined
standard value or a must-refuse reason.

The public-master baseline is 159 `MATCH`, 2 `REFUSE`, 21 `DIVERGE`, 1
`EXTRACT`, and 1 `TIMEOUT`. Running `python3 harness/c2_battery.py
--source-root <pinned-c-testsuite>/tests --check-manifest` passes.

CI wiring is a separate request to ls-python because `tools/ci.sh` is owned by
that lane. The battery is ready for a CI phase that runs its replay and reports
the baseline reds by row.

REQUEST ls-python: add a C2 long phase that runs
`python3 harness/c2_battery.py --source-root <pinned-c-testsuite>/tests --run`
with the pinned C toolchain and the committed manifest. The phase should fail
on a new `DIVERGE`, timeout, missing source hash, or missing oracle/standard
field, while retaining the current public-master baseline of 159 `MATCH`, 2
`REFUSE`, 21 `DIVERGE`, 1 `EXTRACT`, and 1 `TIMEOUT` as named rows until each
is repaired. This request does not change `tools/ci.sh` in the C lane.
