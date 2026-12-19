# Landing queue

Updated 2026-12-19 UTC from the ls-sv3 inbox and the current worktree.

The queue is processed in order. A fixture-only packet is eligible for the automatic
path only when its patch adds files under one new `Examples/**/<fixture>/` directory
(and optional documentation lines), with no edits to an existing fixture, extractor,
harness, tool, Lean model, or build file. It must pass `tools/check_packet.py` on the
current public master before landing.

## Ordered packets

| Order | Packet | Classification | Gate state |
| --- | --- | --- | --- |
| 1 | `SV2-PACKAGE-ENUM-WIDTH-FAMILY-RECUT3` (`aca26775f2742f8725b642444cc785af5cbd9a0e`) | normal packet, edits existing examples plus extractor and harness | audit and farm are recorded, required ls-sv4 transition line is absent |
| 2 | `SV4-PRIMITIVE-INITIAL-INPUT-WRONG-20261219` | normal packet, changes `LeanModels/Sv/Kernel/CoreMemExec.lean` | audit and suite counts are recorded, fresh farm NEW=0 for the corrected patch is absent |
| 3 | `SV4-WARNING-CONTAINMENT-REACHABLE-RECUT2` | normal extractor/refusal packet | audit recorded, no fixture-only eligibility |
| 4 | `SV4-ASSERTCONTROL-CONCURRENT-RECUT` | normal extractor/refusal packet | audit recorded, no fixture-only eligibility |
| 5 | `HARNESS-ALIAS-ROUTE-402fb6e89` | tests-only packet, edits harness files | audit recorded, no fixture-only eligibility |

## Fixture-only candidates

None is currently staged in this lane's outbox. The preserved local patches under
`outbox/queue-preserve/` are excluded because they edit existing files or are only
historical stack evidence. The receipt directories under `outbox/` likewise edit
existing example fixtures and are not fixture-only under the checker rule.

When a new fixture-only packet arrives, run the checker against current master,
record its receipt here, and land that packet before starting another non-fixture
packet. A failed or missing checker is a gate wait recorded in the journal, followed
by the next independent item.
