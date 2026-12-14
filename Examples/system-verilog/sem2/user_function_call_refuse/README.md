# Continuous user-function call refusal

This neutral wall covers a continuous assignment whose right-hand side calls a
procedural user function under IEEE 1800-2023 §§10.4 and 13.4. The approved
Slang envelope retains the call expression; canonical E refuses initial-state
execution with `unsupported expression 'CallExpression:user-function'`.
Icarus Verilog 13.0 and Xcelium 24.03-s004 accept the source and agree on six
known/x/z rows. No simulator result is substituted for the canonical refusal.
