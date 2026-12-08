# C1-S7 pointer/VLA clean-room rows

The permanent rows in `harness/c_audit_battery/audit12/s7_cleanroom/` are the 40 clean-room programs used to audit C1-S7. They cover VLA row indexing, pointer addition and subtraction, aliases, increments, element differences, changed bounds, scalar and aggregate element types, nested rows, loops, reassignment, and casts.

`harness/c_s7_cleanroom_test.py` compiles every unchanged source with the pinned Clang and GCC at `-O0` and `-O2`, then runs Clang's ASan+UBSan build. A row is accepted by this oracle replay only when all four native runs agree and the sanitizer run has the same exit and no diagnostics. Model admissions and refusal boundaries remain recorded in the lane audit packet.
