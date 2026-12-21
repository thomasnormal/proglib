# SV2 census triage 1351–1360 static reconciliation

Review base `064985c3a66`, derived from public master
`fe5fb7d6327f42a2b0b34e538fd0c48327f483df`. The source packet is
`sv-red/outbox/SV2-TRIAGE-1351-1360-20261219.md`.
It is a static source/envelope reconciliation and makes no runtime or
simulator claim.

## Results

Rows 1351–1358 are source- and envelope-admitted for the enum-width,
package-cast-cascade, and parameter-sized signal-cast families. Rows 1359 and
1360 retain the declared `ConversionExpression:parameter-dependent-width`
refusal, with `Unsupported` at the process value and the same refusal tag in
the envelope. These are loud boundaries for runtime parameter-dependent
conversion widths. No metadata drift was found.

No generated envelope, RTL, expectation, or refusal metadata was changed. The
prepared receipt's runtime-pending status remains unchanged. This packet does
not promote any row to a runtime or cross-simulator count.

## Checks

`python3 tools/docs_check.py` passed 89/89 marked blocks and `git diff --check`
passed. The candidate patch is intentionally empty.
