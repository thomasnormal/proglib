# Direct declaration-identity sequencing class

This evidence slice isolates expressions whose scalar objects are identified by
Clang declaration identity and whose sequencing is already handled by the
current C evaluator. It is based on public master `8ddbe762b` and uses the
approved Clang 21.1.8 extractor and `c-torture-run`.

| source | sha256 | parser form | model | Clang/GCC exits |
| --- | --- | --- | --- | --- |
| `direct.c` | `3f7847fa983aeaae1c5dd408c3f0d61aa1f347841d2eb497a5d7de3bd03272c2` | `x = f(x)` | 5 | 5/5/5/5 |
| `readwrite-defined.c` | `595cf89f0ee1fd5e0257542d177b53e84f12860fa368f5356158f56ae1efa119` | `x = x + 2` | 6 | 6/6/6/6 |
| `pure.c` | `804b50a4e27accc3c0782486e2be45303e78c61bf349269e31bc4fc7719d0eea` | pure `f(x, 2)` call | 6 | 6/6/6/6 |

The four native columns are Clang O0, Clang O2, GCC O0, and GCC O2. All three
sources extract successfully, and all model values agree with the native exits.
The rows are defined and contain no unsequenced conflicting side effect.

C23 §6.5.16p3 sequences the assignment side effect after the value computation
of its operands. A call's effects complete before the next full expression, and
C23 §6.5.2.2p10 leaves only the argument evaluation order unspecified. The
current `assignmentHasUnsequencedWrite`, `compoundAssignmentHasUnsequencedWrite`,
and `hasArgConflict` predicates preserve these distinctions using parser-owned
expression nodes and declaration identities.

This class has no implementation delta. It is a control set for the seven
live over-refusal rows in `docs/c-unsequenced-price-live-20261209.md`. Any
future admission must begin with a parser class that is currently refused and
must retain unresolved pointer, subscript, arrow, union, and unknown-callee
conflicts as refusals until an all-orders proof exists.
