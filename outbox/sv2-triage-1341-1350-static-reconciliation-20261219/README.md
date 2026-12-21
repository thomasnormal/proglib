# SV2 census triage 1341–1350 static reconciliation

Review base `fe5fb7d6327f42a2b0b34e538fd0c48327f483df`, matching the prepared
source packet `sv-red/outbox/SV2-TRIAGE-1341-1350-20261219.md`
with manifest SHA-256
`4870da6961891d44c7971e5c372ebc9eab97ae1821268613a26862e8d2522373`.
This is a static envelope reconciliation. It makes no new simulator or runtime
claim for rows 1341–1346.

## Reconciliation

Rows 1341, 1343, and 1346 retain their source-aligned refusals
`InsideExpression:default-point`, `ImmediateAssertion:warning-action`, and
`SubroutineSymbol:Subroutine`/`CallExpression`, respectively. Rows 1342 and
1344 have no `Unsupported` node and are recorded as loader-admitted metadata,
with runtime and scheduling evidence still pending.

Row 1345 has a metadata drift that remains explicit. The prepared status was
`NONE`, but the current envelope retains `SubroutineSymbol:body` at
`/design/modules[0]/functions[0]/body` for the multi-statement function body.
The row is therefore not refusal-free and is not promoted by this packet.

Rows 1347–1350 have no `Unsupported` node and remain admitted sized/unsigned
cast rows. The existing receipt
`outbox/SV2-RUNTIME-1347-1350-20261219.md` records four Icarus Verilog 13.0 /
canonical-E passes and no Xcelium result. That receipt is carried as existing
evidence only and is not broadened here.

No generated envelope, RTL, expectation, or refusal metadata was changed by
this reconciliation. The empty candidate patch records that this packet is a
review of the prepared census rather than a source change.

## Checks

`python3 tools/docs_check.py` and `git diff --check` were run on the review
worktree. No full build, Xcelium run, or schedule-independence claim is made.
