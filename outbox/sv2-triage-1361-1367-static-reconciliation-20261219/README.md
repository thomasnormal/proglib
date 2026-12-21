# SV2 census triage 1361–1367 static reconciliation

Review base `70c5fbe8ee1`, derived from public master
`fe5fb7d6327f42a2b0b34e538fd0c48327f483df`. The source packet is
`sv-red/outbox/SV2-TRIAGE-1361-1367-20261219.md`,
whose prepared source pin is older (`c2f132c1c54f9d771f462d0131fcf2fee99c02e5`).
This review makes no runtime or simulator claim from that stale packet.

## Reconciliation

Rows 1361 and 1367 retain their declared refusals
`ConversionExpression:parameter-dependent-width` and
`ConversionExpression:Explicit`, respectively. Their source-aligned
`Unsupported` nodes remain loud. Rows 1362–1366 are the five parameterized
memory-bit cast rows. The current lane commit `70c5fbe8ee1` admits their
source-shaped equal-width ternary memory bases through `elemOf`. Their
canonical-E and Icarus receipts are recorded in the sibling packet
`sv2-param-cast-memory-bitsel-1362-1366-20261219`.

No generated envelope, RTL, expectation, or refusal metadata was changed by
this reconciliation. The stale-source caveat means this packet does not
promote rows 1361 or 1367, and it does not replace the focused memory-cast
receipt.

## Checks

`python3 tools/docs_check.py` passed 89/89 marked blocks and `git diff --check`
passed. The candidate patch is intentionally empty.
