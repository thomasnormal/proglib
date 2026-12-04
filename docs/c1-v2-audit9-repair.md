# C1 v2 audit-9 repair status

Audit-9 rejected the held C1 v2 tip on four findings.

| finding | current receipt |
| --- | --- |
| F1 offset, name, or traversal joins | `f814333f3`, `40f809663`, `8c3ce9b80`, and `706691ba4` remove enum offset fallback, literal probe joins, record-layout ordinal recovery, and its dead traversal code. Missing parser identity is loud. |
| F2 retained legacy evaluator | `1ebd1e5ec` retains an independent integer-literal evaluator fragment and a compiling conservativity theorem over a decidable AST class. |
| F3 no-drop/layout gate | `bd702faf3` records the post-F1 gate replay. The structured-bound gate reports 338 checked rows, zero converted rows, zero loud rows, and four compiler-rejected rows. The layout self-test passes. |
| F4 standing baseline | `997eeea73` records the post-F1 342-row replay. It names 274 current reds and records 261 DIVERGE, 46 REFUSE, 26 MATCH, and 9 ORACLE. |

The held branch remains unlanded. The fresh attack battery and the audit-8
baseline still require a complete replay after these repairs before another
audit request.
