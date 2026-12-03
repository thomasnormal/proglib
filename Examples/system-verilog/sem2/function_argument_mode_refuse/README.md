# Unsupported output and ref function formals

These two clean-room sources retain legal automatic functions with `output`
and `ref` formals. IEEE 1800-2023 §13.5 requires runtime aliasing and copyback
for those modes. Canonical E keeps the declarations source-shaped and refuses
them by the named `SubroutineSymbol:formal` boundary until that activation
storage is modeled. Icarus Verilog 13.0 and Xcelium 24.03-s004 provide the
source rows for known and x inputs.
