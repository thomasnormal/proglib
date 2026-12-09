# Live C wall endpoint

The pinned C1 300-file survey and its wall prices now cover every dynamic
first-refusal class in the current sample. The live result is 228 MATCH, 24
model refusals, 11 UB refusals, 3 libc/profile refusals, 2 ingestion failures,
and 31 frontend rejections, with zero DIVERGE and zero runner errors.

The remaining walls are explicit parser or language-profile boundaries. They
include GNU statement expressions, address labels, `__builtin_classify_type`,
`__builtin_return_address`, long double and complex representations,
integer-pointer exposure, VLA type evidence, frontend diagnostics, and
undefined behavior. The one semantic implementation in this sequence,
comma-sequenced plain assignment, passed its changed-target 42-job gate and
left the frozen C1 verdict counts unchanged.

`harness/c_survey.py --self-test` passes. The live survey manifest and all wall
price receipts are committed on public master. No further semantic construct is
selected from this stale 2026-12-09 sample without a new pinned-corpus run or a
new lead decision. This endpoint records evidence only and changes no semantics.
