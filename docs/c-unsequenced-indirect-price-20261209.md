# Indirect-designator sequencing price

The next live unsequenced class is assignment through pointer designators. The
current model conservatively refuses because runtime pointer identity and object
ranges are not represented by `lvalueKey`.

| source | sha256 | native Clang/GCC O0/O2 | current model |
| --- | --- | --- | --- |
| `indirect-distinct-arrays.c` | `7500555ae20a9c8983ac763bbd6390fc24ad2f7f3c34aed2c2a42f830142b794` | 117 / 117 / 117 / 117 | refusal: assignment sequencing |
| `indirect-distinct-elements.c` | `e32bad66e6e5bed834fd0c38f1dfa3c5ee3f519432a97bd098d7a5c33cc3ec4b` | 217 / 217 / 217 / 217 | refusal: assignment sequencing |
| `indirect-same-pointer.c` | `45262219197006f43b6e96505345a96b8682c1d9f28dba24ed7e0ecabf83cde2` | 0 / 0 / 0 / 0 | refusal: assignment sequencing |

The first two rows are defined by C23 §6.5p2 and §6.5.16p3 because the pointer
increments designate distinct scalar objects. The third row has two unsequenced
modifications through the same pointer object under §6.5p2. Its native value is
not evidence of defined behaviour. The model's refusal is retained for that
control.

A future admission needs parser-native pointer expressions plus a proof that
their resolved allocation ranges are disjoint. Source spelling, pointer variable
names, and a left-to-right run do not establish that fact. This price therefore
closes the next class as a design boundary without changing semantics.
