# Module-scope dynamic-array initializer size

IEEE 1800-2023 §7.5.1 makes `int values[] = new[7]` allocate seven elements before procedural execution. Section 7.11 requires `$size(values)` to return 7. The source exercises the module-scope declaration initializer and the size query.

Icarus Verilog 13.0 and Xcelium 26.09-s001 both print `PASS`. The candidate prints `PASS`. The hidden size state starts at 7 for this declaration, while procedural dynamic-array declarations still start at zero and update at their `new[N]` statement.
