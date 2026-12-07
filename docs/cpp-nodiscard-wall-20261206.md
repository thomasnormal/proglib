# C++ nodiscard wall, 2026-12-06

This tests-only battery runs two unchanged C++23 `[[nodiscard]]` declarations
through the shared front door. Clang 21.1.8 returns zero at O0, O2, and
ASan/UBSan for both rows. The model loudly refuses both declaration shapes.
No C++ semantic definition changes and no C++ runner result is claimed.

| row | construct | front-door result | native result |
| --- | --- | --- | --- |
| `nodiscard-function` | nodiscard function declaration and call | loud refusal | exit 0 at O0/O2/ASan+UBSan |
| `nodiscard-type` | nodiscard class declaration | loud refusal | exit 0 at O0/O2/ASan+UBSan |
