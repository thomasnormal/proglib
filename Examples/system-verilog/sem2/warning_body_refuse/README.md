# Warning body refusal

The source is legal SystemVerilog, but `$warning` writes the simulator's
severity stream. The retained self-check observable has no diagnostic channel,
so the approved extractor now refuses the task as `SysCall:$warning` instead of
silently erasing it (IEEE 1800-2023 §20.10).

Icarus Verilog 13.0 and Xcelium 26.09-s001 both emit a warning followed by
`PASS`; no simulator answer is used for the refusal row.
