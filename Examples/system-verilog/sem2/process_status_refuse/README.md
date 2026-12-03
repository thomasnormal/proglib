# `std::process` property refusal

IEEE 1800-2023 §18.6 gives process handles lifecycle and status semantics.
The flat self-check state has no process identity or scheduler, so the
extractor refuses `p.status` as `ClassProperty:process::status` instead of
folding it to a constant. The same named refusal covers `kill`, `await`,
`suspend`, `resume`, and other built-in process members.

The other class-shaped handlers were reviewed while containing this wall.
Their narrow source-pure boundaries remain explicit and are not process
properties.

| class family | retained boundary | stateful members remain loud |
| --- | --- | --- |
| `mailbox` | literal `new()`, empty `num`, and checked literal queue rows | aliases, dynamic messages, blocking and non-literal operations |
| `semaphore` | literal constructor and source-ordered literal key operations | dynamic key counts, aliases, and scheduler-dependent calls |
| `event` | untouched `triggered` query | trigger and wait operations |
| `std::process` | none | `status`, `kill`, `await`, `suspend`, `resume`, and every other member |

The receipt checks the process row through the ordinary extractor boundary and
the source envelope retains the named `ClassProperty:process::status` node.
