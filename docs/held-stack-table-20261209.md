# Held-stack disposition

This table is measured from the C lane's held branch against
`origin/master` `b45c495568ef7c62f1de8de02182f79b42b9609c` after fetching the
current source. The counts come from `git rev-list` and `git cherry`, not from
commit-message estimates.

| disposition | commits | treatment |
| --- | ---: | --- |
| superseded on master | 41 | Drop from the held branch. `git cherry -v origin/master HEAD` marks these patch-equivalent commits with `-`. |
| tests/docs only | 12 | Land as small audit-free slices after current-tip checks. They do not change C or C++ semantics. Four earlier tests/docs commits are now patch-equivalent to public master. |
| semantic | 94 | Re-cut into independently audited slices, in dependency order. The C VLA identity and sequencing families come first, followed by the remaining C memory/evaluator changes. |
| **total held** | **147** | The table accounts for every commit in `git rev-list origin/master..HEAD`. |

The semantic group contains the parser-native VLA-bound, identity-join,
sequencing, and containment changes. It must not be landed as one batch. Each
re-cut names its exact current-master base, carries the clause and operand
combination table, runs the pinned Clang/GCC O0/O2 and sanitizer battery, and
waits for audit before landing. The tests/docs group can be drained between
those audits. The held worktree itself remains untouched while this plan is
executed.

**HELD-STACK TABLE 2026-12-09**
