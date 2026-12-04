# Aggregate output port target

This parser-native receipt exercises an output port connected to a whole unpacked aggregate under IEEE 1800-2023 §23.2.2. The ordinary canonical-E hierarchy route retains the source-shaped aggregate, then refuses at `PDesign.instantiateE2` with `decl 'state': unrecoverable packed dimensions`. The refusal is pinned in Lean. Xcelium 24.03-s004 supplies four x/z source rows, while Icarus Verilog 13.0 rejects the aggregate-port syntax, so no Icarus value row is claimed.
