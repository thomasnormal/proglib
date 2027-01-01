# Packed dimensions following a typedef

IEEE 1800-2023 §§6.18 and 7.4.1 place the element definition in its declaring
scope. A packed range written after the type name uses the enclosing scope.
In `vector.sv`, the module's `N` controls the outer range even though the
package also declares `N`. The two-bit element gives a four-bit vector at
the default and a six-bit vector at the override.

In `qualified.sv` the packed struct includes one more bit (§7.2.1). Its
field offsets are currently represented only at a fixed layout. The
extractor refuses this family with `VariableSymbol:default-point-aggregate`
at both points. Reusing the five-bit layout would discard the top two
bits at the override and turn the reduction of `7'b1000000` into zero.

From the repository root, build `LeanModels.Sv.Ingest2` and
`LeanModels.Sv.Kernel.CoreMemExec` with Lake, then run
`python3 Examples/system-verilog/sem2/typedef_packed_ranges/check.py`.
The checker extracts fresh envelopes, compares Icarus and Xcelium for
both designs, and checks canonical E's vector outputs and struct refusal.
Set `XRUN` to the reference simulator wrapper if needed.
