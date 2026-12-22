# Scoped-member `$bits` admission

This neutral source uses a package-scoped packed struct and asks for
`$bits(header_zero.sequence_f)` in a package `localparam`. IEEE 1800-2023
§20.6 defines `$bits` as a constant expression, and §7.2 defines the packed
struct member layout. The ordinary canonical-E route reaches an earlier
package-aggregate admission wall. It refuses during defaults elaboration
instead of evaluating a second expression language or dropping the member
selection.

The canonical E route now binds the fixed-width packed struct through the
ordinary package-constant value store. The retained `PartSel` for
`header_zero.sequence_f` and `$bits` result to 8 bits. Icarus Verilog 13.0
elaborates the module ports as 12 bits and matches four 12-bit known/X/Z rows.
Xcelium 24.03-s004 runs the source but warns that the module ports are 8 bits,
then returns `z00`, `zb0`, `zxx`, and `zzz` for the same 12-bit testbench
drives. This simulator disagreement is recorded without choosing an oracle
result.
