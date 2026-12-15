# Parser-failure refusal

This clean-room source places an undeclared signal in a clocked assignment
under IEEE 1800-2023 §§9.2.2.4 and 11.2. The approved Slang frontend reports
the parser diagnostic and emits no symbolic envelope, so canonical E has no
execution row. Icarus Verilog 13.0 and readiness-gated Xcelium 24.03-s004
independently reject elaboration; no simulator fallback is selected as
language semantics.

Run the refusal receipt with
`python3 Examples/system-verilog/sem2/parser_failure_refuse/check.py`.
