# C1-S3 clean-room rows, 2026-12-08

The permanent battery in `harness/c_audit_battery/audit11/` retains 197
verbatim C programs delivered in the C1-S3 R4, R5, and R7 clean-room audits.
The files are prefixed by series and listed with SHA-256 hashes in
`SHA256SUMS.tsv`. R4 covered pointer-size and alias-sensitive VLA layouts. R5
covered over-refusal attacks including pointer-to-VLA `sizeof`. R7 covered the
accepted scalar, declarator, typedef, cast, and nested-bound matrix. Their
native compiler, sanitizer, extractor, and model receipts remain in the audit
packets. This slice changes no parser or semantics definition.
