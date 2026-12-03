# C1 v2 audit delta

Measured on the held branch with Clang 21.1.8, GCC 11.5.0, and the
lane-owned parser plugins.

## Batteries

| battery | MATCH | REFUSE | EXTRACT | DIVERGE | ORACLE | new reds | stale reds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| standing comparison (342 rows) | 192 | 42 | 63 | 36 | 9 | baseline-dependent | baseline-dependent |
| audit-7 171 rows | 74 | 26 | 45 | 18 | 8 | compared with master | compared with master |
| audit-8 139 rows | 76 | 34 | 18 | 8 | 3 | 0 | 0 |

The current ordinary CI manifest contains 371 rows. Its held-tip run is 250
`MATCH`, 112 `REFUSE`, one `EXTRACT`, zero `DIVERGE`, and eight `ORACLE`.
The 342-row line above remains the frozen master-versus-tip comparison used
for the C1 audit delta.

The audit-8 replay has 29 known/current reds, zero new reds, and zero stale
reds. The audit-7 divergences are the same rows that diverge on public master.
Across the corrected standing comparison, no public-master `MATCH` row became
`REFUSE`, `EXTRACT`, or `DIVERGE` on the held tip. The corrected audit-8
comparison likewise has zero public-master `MATCH` to non-`MATCH` changes.

## CI evidence

The C-only long selection ran both C phases. `c-audit8-differential-tests`
passed with zero new or stale reds. `c-differential-tests` completed with the
same eight `ORACLE` rows already present in the ordinary battery, so its
generic phase command exited nonzero because it does not pass
`--allow-oracle`. The authoritative rerun over the current 371-row ordinary
manifest classified 250 rows as `MATCH`, 112 as `REFUSE`, one as `EXTRACT`,
and eight as `ORACLE`. The eight oracle-only rows are
`zero-preserving-transcendentals-ieee`, `bool-literal`,
`alignof-aligned-typedef-and-array`, `alignof-unevaluated-variable-bound`,
`gnu-alignof-aligned-declaration`, `structured-enum-fixed-underlying-uchar`,
`canonical-empty-scalar-initializer`, and `corpus-c23-bool-1`. The prior
header-registry divergence was removed by
`3a2b06df7` and `29b356800`, and both header-registry focused rows now MATCH.

The notebook phase was not part of the C-only run. Earlier combined CI had a
separate kernel-start failure in the shared notebook environment due to
missing `ipykernel_launcher`.

The current cpp+infra fast selection passed `tool-self-tests`, `private-names`,
`docs-check`, and all other selected phases. Its only failure is the existing
`lean-comment-forms` scan reporting twelve orphan comments in the scratch Lean
source tree. With the approved Clang and all four lane-owned plugins exported,
the C self-tests pass.

## Remaining audit boundary

The held tip has no right-to-wrong regression against public master in these
two audit batteries. Audit-7 still contains 18 rows that both tip and master
classify as divergent, so this report does not claim `AUDIT-READY C1 v2`.
