# C++ static_assert wall, 2026-12-07

This tests-only battery runs two unchanged C++23 `static_assert` declarations
through the shared front door. Clang 21.1.8 returns zero at O0, O2, and
ASan/UBSan for both rows. The model matches both rows with value zero. No C++
semantic definition changes and no C++ runner result is claimed.

| row | construct | front-door result | native result |
| --- | --- | --- | --- |
| `static-assert-bool` | boolean static assertion | MATCH, value 0 | exit 0 at O0/O2/ASan+UBSan |
| `static-assert-message` | message-bearing static assertion | MATCH, value 0 | exit 0 at O0/O2/ASan+UBSan |
