# Comma-sequenced assignment boundary

The live unsequenced wall selected a direct scalar sub-class that the current
assignment gate refuses. The four clean-room sources below were run unchanged
through the approved Clang 21.1.8 and GCC compilers at C23/C2x `-O0` and `-O2`.
Clang ASan plus UBSan with `-fno-sanitize-recover=all` emitted no diagnostic for
all four sources.

| source | sha256 | native exits Clang O0/O2, GCC O0/O2 | current model |
| --- | --- | --- | --- |
| `comma-postinc.c` | `2b3f9d49e889b115a3996adbc024b07dc420b092055b122cd6fc86d8bf2cc66c` | 2 / 2 / 2 / 2 | refuses assignment sequencing |
| `comma-assign.c` | `680382c7cc32184bae4ef38c4ea43bfc31414dccaefeffd4b9251f73408dcfdc` | 2 / 2 / 2 / 2 | refuses assignment sequencing |
| `comma-read.c` | `3ed216a9a49ce49f622eb44d3663fda12f79be36db26f040211c751f3d2fbc26` | 1 / 1 / 1 / 1 | refuses assignment sequencing |
| `ub-postinc.c` | `2fff15e100bc66d2ce2996305c2dd557e3782e52a72770d785a58aeeb5f6e3aa` | 1 / 1 / 1 / 1 | refuses assignment sequencing |

The first three programs are defined because C23 §6.5.17 sequences the left
operand of the comma operator before its right operand. The outer assignment
store is sequenced after the value computation of both operands by C23
§6.5.16p3. Their ASTs are `BinaryOperator(op="=")` whose RHS contains a
`ParenExpr` around `BinaryOperator(op=",")`. The side effect is inside the
comma's left child. The fourth program has `BinaryOperator(op="+")` in the RHS,
so the post-increment and outer assignment modification are unsequenced and
remain undefined under C23 §6.5p2.

The current `assignmentHasUnsequencedWrite` walks the RHS write set without
retaining the parser's comma sequencing relation. A sound implementation must
make the conflict predicate flow-aware for parser nodes. It may discharge a
write/read conflict when the write is in the left arm of a comma and the read or
outer store is in the right arm or after the comma. It must keep generic binary
operands, pointer and subscript designators, union members, and unknown calls on
the conservative refusal path until their own all-orders conditions are proved.

This is an implementation design and differential row item. No semantic change
is made by this commit. The next item is the narrow AST-node implementation for
comma sequencing, with a retained refusal control for `ub-postinc.c` and a
conservativity check for ordinary direct assignments.
