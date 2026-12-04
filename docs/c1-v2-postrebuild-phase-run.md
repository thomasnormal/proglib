# C1 v2 post-rebuild C-phase run

Measured on the held branch after rebuilding the four lane-owned Clang plugins
from the approved `/scratch/thomas-ahle/tools/clangdev-21.1.8` prefix.

The command was

```text
LEAN_C_CLANG=/scratch/thomas-ahle/tools/clangdev-21.1.8/env/bin/clang \
LEAN_C_GCC=/usr/bin/gcc \
tools/ci.sh --long --lane c
```

Both C phases were selected and ran to completion.

| phase | result | evidence |
| --- | --- | --- |
| `c-audit8-differential-tests` | PASS | 29 baseline reds, 0 new reds, 0 stale reds |
| `c-differential-tests` | FAIL | all rows completed, with eight ORACLE rows and no `--allow-oracle` flag |

The generic C phase's nonzero exit is caused by its existing ORACLE policy. The
rows have no claimed oracle result and are not converted into matches. The
full standing replay with `--allow-oracle` is recorded in
`harness/c_audit_battery_baseline.json` at 192 MATCH, 41 REFUSE, 65 EXTRACT,
35 DIVERGE, and 9 ORACLE, with 113 named current reds and no new or stale
baseline rows.
