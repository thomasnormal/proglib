# Generate-if unpacked-array receipt

The source-shaped `generate_if_unpacked_array_canonical_e.sv` fixture exercises an unpacked declaration inside a `generate if` under IEEE 1800-2023 §§7.4 and 27.4. The ordinary canonical-E route retains the generated declaration and executes the fixture at `N=1` and `N=2`.

`Examples/system-verilog/sem2/generate_if_unpacked_array_canonical_e/check.py` regenerates the parser-native envelope byte-identically, builds the `agree` receipt, and compares sixteen rows including unknown and high-impedance inputs. The rows match Icarus Verilog 13.0 (s20250103-64-gdad78d525) and Xcelium 24.03-s004.

The current `agree.lean` receipt returns the same eight output rows at each parameter point. The former refusal expectation is closed on the current ordinary route.
