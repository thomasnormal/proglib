# C++ thread_local wall, 2026-12-07

This tests-only battery runs two unchanged C++23 `thread_local` declarations
through the shared front door. Clang 21.1.8 returns zero at O0, O2, and
ASan/UBSan for both rows. The namespace-scope row matches value zero. The
function-scope row is a loud refusal because direct C++ calls are outside the
tier. No C++ semantic definition changes and no C++ runner result is claimed.

| row | construct | front-door result | native result |
| --- | --- | --- | --- |
| `thread-local-global` | namespace-scope thread-local object | MATCH, value 0 | exit 0 at O0/O2/ASan+UBSan |
| `thread-local-function` | function-scope thread-local object | loud refusal, direct call boundary | exit 0 at O0/O2/ASan+UBSan |
