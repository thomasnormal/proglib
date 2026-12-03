# C1 v2 audit request receipt

The current audit request is
`/var/tmp/thomas-ahle/fleet2/audits/cpp-audit9/REQUEST.txt`. It names held tip
`1ad86f572c680d05824f87257eb8a2061c3b75ec`, public-master ref
`b5a6106266781966405b561ccdbf25acbf50f59a`, and common C1 base
`e190d7464a72162da735d94517722905cc8a61c9`.

The request includes the current ordinary 371-row result, frozen standing,
audit-7, and audit-8 comparisons, the C2 battery and wall-census evidence,
the R1–R13 path check, and explicit checks for parser identity, no-drop
conversion, undefined and unspecified behavior, conservativity, static
lifetime, layouts, extern links, and declaration-site VLA evaluation.

C1 v2 remains held while this review is pending. No C2 or C++ semantic work
is included in the request.
