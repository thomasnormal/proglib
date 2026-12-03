# C1 v2 audit request receipt

The current audit request is the external audit packet's
`audits/cpp-audit9/REQUEST.txt`. It names held tip
`1ad86f572c680d05824f87257eb8a2061c3b75ec`, public-master ref
`5343b5020160371d5792563509a12511fa89488b`, and common C1 base
`e190d7464a72162da735d94517722905cc8a61c9`.

The request includes the current ordinary 371-row result, frozen standing,
audit-7, and audit-8 comparisons, the C2 battery and wall-census evidence,
the R1–R13 path check, and explicit checks for parser identity, no-drop
conversion, undefined and unspecified behavior, conservativity, static
lifetime, layouts, extern links, and declaration-site VLA evaluation.

The public-master ref now includes the landed C2 tests-only slice. Its changes
are confined to `harness/c2_battery.*` and C2 status documentation. No C1
source, extractor, or C1 battery file changed, so the rebase hold remains
valid.

C1 v2 remains held while this review is pending. No C2 or C++ semantic work
is included in the request.
