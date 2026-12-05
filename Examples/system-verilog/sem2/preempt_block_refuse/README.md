# Preemptive blocking-write refusal receipt

This clean-room shape records the IEEE 1800-2023 §4.7 scheduler boundary. A
multi-write blocking process can expose an intermediate write to another
process under an admissible suspension. Canonical E refused it as
`Schedule:preemptive` until issue 13 (2026-11-30); it now loads it with that
open schedule obligation on `q` (status "not established"). E-core-0
(`runner_e0`) still refuses it. The unchanged source rows match Icarus
Verilog 13.0 and Xcelium 24.03-s004.

Receipt command

```text
TMPDIR=<scratch> python3 Examples/system-verilog/sem2/preempt_block_refuse/check.py
```

The current run preserves the E-core-0 `Schedule:preemptive` refusal and
matches four rows on both pinned simulators.
