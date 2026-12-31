# Clocked severity-task process

IEEE 1800-2023 §20.10 defines `$error`, `$warning`, and `$info` as
simulation-only severity diagnostics. This fixture uses only a literal format
string, which Slang records as format metadata with an empty evaluated-argument
list. The canonical E memory executor carries that parser-shaped `SysCall` as
a state-preserving no-op and emits a status that the design contains
simulation-only checks. Calls with evaluated arguments are refused as
`SysCall:<task>:arguments` because their expressions can change design state.
`$fatal` is retained as a named termination task. The canonical E route returns a
named termination result when it is reached.

The source row is guarded by `if (fire)` in an `always_ff` process. Icarus
Verilog 13.0 and Xcelium 24.03-s004 both accept the source. The receipt also
checks `$warning`, `$info`, and `$fatal` variants.
