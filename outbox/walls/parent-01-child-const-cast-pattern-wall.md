# Child explicit-cast and package assignment-pattern wall

Date: 2026-12-20

The neutral source `parent_01_child_const_cast_and_pattern.sv` instantiates a
child whose localparam uses an explicit parameter-width cast and whose package
parameter is a named packed-struct assignment pattern. The approved Slang
extractor succeeds and retains both source-shaped constructs. The ordinary
route refuses before instantiation with these refusal-census results:

```
AssignmentPattern:element PDesign.packageParams (p1_pkg::P_DEF): '{ lo: W'(1), hi: W'(2) }
cross-check: localparam 'P_USE': package-scoped parameter 'p1_pkg::P_DEF'
cross-check: package parameter 'p1_pkg::P_DEF' is not bound: aggregate default shape is unsupported
Instantiation:E:unsupported: child paramEnvH: localparam 'P_USE': package-scoped parameter 'p1_pkg::P_DEF'
```

The canonical runner reaches the same boundary and exits with

```
ERROR: instantiateE2: child paramEnvH: localparam 'P_USE': package-scoped parameter 'p1_pkg::P_DEF'
```

This is a constant-expression and aggregate-value admission wall under IEEE
1800-2023 §§6.24.1 (sized casts), 10.9.2 (assignment patterns), and 23.3
(packages and module instantiation). No canonical output is claimed while the
package aggregate default is refused.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) rejects the unmodified source
at the package assignment pattern with `syntax error` and therefore has no
runtime value rows. Xcelium 24.03-s004 accepts and runs the source, producing

```
ROW known0 i_a=000 o_y=010
ROW ones   i_a=111 o_y=001
ROW alt_a  i_a=101 o_y=111
ROW alt_b  i_a=010 o_y=100
ROW x      i_a=x00 o_y=xxx
ROW z      i_a=z00 o_y=xxx
```

The next implementation step is source-shaped evaluation of package aggregate
assignment-pattern elements and the child parameter environment, then rerun
these rows.
