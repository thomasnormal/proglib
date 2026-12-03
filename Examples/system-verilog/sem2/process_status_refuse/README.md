# `std::process` property refusal

IEEE 1800-2023 §18.6 gives process handles lifecycle and status semantics.
The flat self-check state has no process identity or scheduler, so the
extractor refuses `p.status` as `ClassProperty:process::status` instead of
folding it to a constant. The same named refusal covers `kill`, `await`,
`suspend`, `resume`, and other built-in process members.
