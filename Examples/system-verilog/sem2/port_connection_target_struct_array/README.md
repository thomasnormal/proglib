# Port-connection target wall

This parser-native receipt follows a generated-register-shaped output connection with an unpacked aggregate under IEEE 1800-2023 §§23.2.2 and 23.3.3. The ordinary canonical-E hierarchy route currently refuses during `PDesign.instantiateE2` with `decl 'state': unrecoverable packed dimensions`; the exact refusal is pinned in Lean. Xcelium 24.03-s004 supplies four source rows `0000`, `1111`, `xxxx`, and `zzzz`. Icarus Verilog 13.0 rejects the unpacked aggregate-port syntax, so no Icarus value row is claimed.
