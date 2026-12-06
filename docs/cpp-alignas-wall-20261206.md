# C++ alignas wall, 2026-12-06

This tests-only battery runs two unchanged C++23 `alignas` declarations through
the shared front door. Clang 21.1.8 returns zero at O0, O2, and ASan/UBSan for
both rows. The model loudly refuses both parser-native declaration shapes. No
C++ semantic definition changes and no C++ runner result is claimed.

| row | construct | front-door result | native result |
| --- | --- | --- | --- |
| `alignas-local` | aligned local scalar | loud REFUSE | exit 0 at O0/O2/ASan+UBSan |
| `alignas-struct` | aligned class definition | loud REFUSE | exit 0 at O0/O2/ASan+UBSan |
