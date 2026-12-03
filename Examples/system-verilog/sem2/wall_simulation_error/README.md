# Clocked severity-task process

IEEE 1800-2023 §20.10 defines `$error`, `$warning`, and `$info` as
simulation-only severity diagnostics. They evaluate their arguments and report
outside the design state. The canonical E memory executor therefore carries
their parser-shaped `SysCall` nodes as state-preserving no-ops and emits a
status that the design contains simulation-only checks. `$fatal` remains a
loud refusal until termination is modeled.

The source row is guarded by `if (fire)` in an `always_ff` process. Icarus
Verilog 13.0 and Xcelium 24.03-s004 both accept the source. The receipt also
checks `$warning`, `$info`, and `$fatal` variants.
