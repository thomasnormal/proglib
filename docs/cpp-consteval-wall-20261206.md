# C++ consteval and constinit wall, 2026-12-06

This tests-only battery runs two unchanged C++23 sources through the shared
front door. Both declarations are valid under C++23 and return zero under
pinned Clang 21.1.8 at O0, O2, and ASan/UBSan. The shared model loudly refuses
them at existing unsupported C++ call/declaration boundaries. No C++ semantic
definition changes and no C++ runner result is claimed.

| row | construct | front-door result | native result |
| --- | --- | --- | --- |
| `consteval-function` | immediate function declaration and call | loud REFUSE, no C++ direct-call rule | exit 0 at O0/O2/ASan+UBSan |
| `constinit-object` | constant-initialized object declaration | loud REFUSE, unsupported declaration node | exit 0 at O0/O2/ASan+UBSan |

The source bodies are embedded in `harness/cpp_consteval_wall_test.py`. The
battery records refusals as walls and does not treat them as model matches.
