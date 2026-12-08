# C1-S3 VLA-bound recut design, 2026-12-08

This design prepares a manual recut from public master `497bbc706`. It does
not claim an implementation or an audit-ready package.

C23 §6.7.6.2 defines a variably modified array bound from the expression in the
parser-owned declarator. The expression is evaluated when the declaration is
reached, and its value determines the extent. A bound expression can be a
literal, an object read, an arithmetic or conditional expression, a cast, a
comma expression, a call, or an increment/decrement expression. A typedef or
`typeof` use preserves the parser's type and bound identity. `sizeof` and
`typeof` have their own unevaluated-operand rules, so an operand bound must not
be re-evaluated by a consumer. C23 §6.8p4 makes the order between parameter
bounds unspecified. If one bound writes an object and another bound reads or
writes that same object, the extractor must refuse before assigning a value.

The recut must retain one parser-native bound tree and one declaration identity
for each bound. It must not infer identity from source spelling, source
offset, or a guessed pointer target. A unary-dereference lvalue has no admitted
points-to fact in the current envelope. The conservative result for any bound
writer containing unary dereference is the existing §6.8p4 refusal.

| family | context | operands and cases | required route |
| --- | --- | --- | --- |
| scalar | automatic object | literal, local read, signed arithmetic, conditional, comma | evaluate once at declaration and retain bound identity |
| scalar | automatic object | cast, unary plus/minus, call result | evaluate parser tree, preserve operand type |
| side effect | automatic object | post/pre increment, compound assignment, nested assignment | refuse if the write conflicts with another bound under §6.8p4 |
| parameter | function definition | one bound, multiple bounds, reversed order | preserve parameter group and compare every pair |
| parameter | function definition | direct declaration writer, nested writer, array/member lvalue writer | collect every parser-owned writer, never only the first |
| parameter | function definition | unary-dereference writer, reversed and compound forms | refuse unresolved dereference writer |
| type reuse | typedef/typeof | same bound reused, changed local object, pointer-to-VLA | retain the original parser identity and do not re-evaluate |
| type reuse | sizeof | VLA object, pointer-to-VLA, nested VLA type, fixed-size operand | use parser-provided result or refuse unspecified/unsupported form |
| nesting | arrays | 2-D and 3-D bounds, inner bound side effects, nested VM type | refuse nested VM containment when the rule cannot prove order |
| storage | static/extern | static VM object, block extern, header/global bound | apply storage and linkage refusal before evaluation |
| domain | bound value | zero/negative, division by zero, signed overflow, indeterminate read | refuse with the existing clause-specific marker |

Permanent clean-room rows from C1-S3 R7 and later attacks must be replayed for
every combination above at pinned Clang and GCC O0/O2 with Clang ASan/UBSan.
The current public tree already carries the C1-S6 dereference rows in
`harness/c_audit_battery/audit10/`. The VLA recut must add its own rows before
an auditor packet is cut.
