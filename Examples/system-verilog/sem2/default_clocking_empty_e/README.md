# Empty default clocking admission

This fixture covers the narrow IEEE 1800-2023 §14 boundary. An unused empty
`default clocking` declaration is metadata-only and loads beside a register.
Clocking items, `@cb`, `cb.x`, and `##N` remain explicit extractor refusals.

The receipt runs Icarus Verilog 13.0 and Xcelium 24.03-s004. Icarus has no
clocking-block parser and reports its syntax refusal. Xcelium supplies the four
value rows for the admitted source and elaborates the negative sources where
the extractor remains loud.
