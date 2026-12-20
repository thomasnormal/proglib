# Nested child package-cascade wall

Date: 2026-12-20

The neutral source `parent_10_top_nested_child_refusal.sv` has a clean top and
mid module, but its two-level child hierarchy reaches package constants defined
by `$clog2`. The approved Slang extractor succeeds and retains the hierarchy.
The ordinary route refuses at the child parameter environment with

```
{"construct":"cross-check","function":"PDesign.crossCheck","message":"p10_leaf: localparam 'P_DER': package-scoped parameter 'p10_pkg::P_SH2'","stage":"ordinary"}
{"construct":"cross-check","function":"PDesign.crossCheck","message":"p10_leaf: package parameter 'p10_pkg::P_SH' is not bound: unsupported node 'Syntax:Identifier:unresolved' in a constant context","stage":"ordinary"}
{"construct":"cross-check","function":"PDesign.crossCheck","message":"p10_leaf: package parameter 'p10_pkg::P_SH2' is not bound: it reads 'p10_pkg::P_SH', which is not bound","stage":"ordinary"}
{"construct":"Instantiation:E:unsupported","function":"PDesign.instantiateE2","message":"child paramEnvH: localparam 'P_DER': package-scoped parameter 'p10_pkg::P_SH2'","stage":"ordinary"}
```

This is an admission wall under IEEE 1800-2023 §§7.4.1 (constant ranges), 20.8
(`$clog2`), and 23.3 (nested hierarchy and packages). No canonical output is
claimed because the child package cascade remains unbound.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 both
accepted the unmodified source and agreed on the four rows at the nested
hierarchy's default `ROWS=8`:

```
ROW known0 i_r=0000 o_ok=1
ROW ones   i_r=1111 o_ok=1
ROW x      i_r=0x00 o_ok=x
ROW z      i_r=z000 o_ok=x
```

The next implementation step is to propagate parser-native package constant
bindings through nested child parameter environments, then rerun these rows.
