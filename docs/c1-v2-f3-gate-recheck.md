# C1 v2 F3 gate recheck

The post-audit held tree was replayed with the lane-owned Clang/LLVM 21.1.8
prefix and rebuilt parser plugins.

```text
c_structured_bound_gate: checked 338 rows, converted=0, loud=0, compiler_rejected=4
c_record_layout_determinism: self-test ok
```

`c_structured_bound_gate.py` inspects `bound_count` only when the structured
probe emits that field. Constant `TypeLayout` observations therefore remain
layout facts and are not treated as variable-array bound trees. Rows rejected
by Clang are counted separately and must be marked `refuse` or `extract` in the
manifest.

The full held-tree checks also pass `extract.py --selftest`, `lake build
c-torture-run` with 42 jobs, `tools/docs_check.py` 85/85, and
`tools/check_private_names.py` with zero findings.
