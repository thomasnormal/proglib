# Held-stack disposition, 2026-12-10

This measurement uses the held lane branch and public
`origin/master` `554b28760de785600bbe281ff956d2878f21c3cc`. `git cherry -v`
reports 147 commits in the held history, with 41 patch-equivalent commits
already represented on public master and 106 commits still unique.

| disposition or family | commits | action |
| --- | ---: | --- |
| superseded on public master | 41 | drop the held copies |
| C VLA/parser semantic and tool families | 94 | re-cut in ordered audited slices, beginning with the accepted S7b boundary and then one clause-first family at a time |
| stale tests and documentation | 12 | drop the old receipts after retaining their evidence in the current documents |
| **held total** | **147** | **41 superseded, 106 unique** |

The 12 unique tests/documentation commits are `8add74783a91`,
`0ec940b1ca79`, `ccb22c7077d`, `3f6acfcccd59`, `0904f1b84b66`,
`997eeea73d47`, `6a2ae699eb96`, `cac0982dd618`, `0a31b375ff6e`,
`c0c7f6fd1d50`, `d6b9eb11e336`, and `0a9a33d961e5`. The three battery
expectation commits still label current parser-native VLA rows as MATCH even
though the current pinned extractor returns the existing loud refusal. The
older C1-v2, wall-battery, and baseline receipts are superseded by later
current-tip receipts. No one of these 12 commits is an independent current
landing candidate.

The 94 unique semantic/tool commits form the VLA bound, parser identity,
record-layout, and sequencing history. They cannot be cherry-picked as
tests-only work because their evidence depends on the semantic changes. Each
future recut must be measured from current public master, include the standard
combination table and clean-room rows, pass the lane gate, and remain frozen
for independent audit before landing.

No semantic change or survey delta is claimed by this disposition.
