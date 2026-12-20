# Package `$clog2` cascade wall

Date: 2026-12-20

The neutral source `parent_08_own_cast_range_and_pkg_cascade.sv` combines a parameter-sized packed range and explicit cast in the parent with package constants defined by `$clog2` and a transitive package-parameter reference. The approved Slang extractor succeeds and retains the source-shaped expressions. The ordinary route refuses before instantiation with these results:

```
Syntax:Identifier:unresolved PDesign.packageParams (p8_pkg::P_SH): P_SZ
cross-check: localparam 'P_DER': package-scoped parameter 'p8_pkg::P_SH_PLUS'
cross-check: package parameter 'p8_pkg::P_SH' is not bound: unsupported node 'Syntax:Identifier:unresolved' in a constant context
cross-check: package parameter 'p8_pkg::P_SH_PLUS' is not bound: it reads 'p8_pkg::P_SH', which is not bound
Instantiation:E:unsupported: localparam 'P_DER': package-scoped parameter 'p8_pkg::P_SH_PLUS'
```

This is a constant-expression admission wall under IEEE 1800-2023 §§6.24.1 (sized casts), 7.4.1 (constant ranges), 20.8 (`$clog2`), and 23.3 (packages and hierarchy). No canonical output is claimed because the package cascade is unbound.

The evidence was rerun after the machine-stall window at the default `W=4`. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 both accepted the unmodified source and agreed on six rows

```
ROW known0 i_a=00000 o_y=0
ROW ones   i_a=11111 o_y=0
ROW alt_a  i_a=10101 o_y=0
ROW alt_b  i_a=01010 o_y=0
ROW x      i_a=x0000 o_y=x
ROW z      i_a=z0000 o_y=x
```

The canonical runner still refuses before execution at `Instantiation:E:unsupported` for `localparam 'P_DER': package-scoped parameter 'p8_pkg::P_SH_PLUS'`. The next implementation step is to evaluate package `$clog2` constants and their transitive references, then rerun the same rows.
