# C23 comma sequencing rows

These unchanged parser inputs cover the assignment conflict boundary added for
C23 §6.5.17. `comma_postinc.c`, `comma_assign.c`, and `comma_read.c` are defined
and return 2, 2, and 1. `ub_postinc.c` is undefined under §6.5p2 and remains a
loud `unsequenced side effects in assignment` refusal. Pinned Clang 21.1.8 and
GCC agree at O0/O2, and Clang ASan/UBSan is clean on the three defined rows.
