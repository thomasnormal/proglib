# Package assignment-pattern and unsigned-range wall

Date: 2026-12-20

The neutral source `parent_06_own_unsigned_range_and_pattern.sv` uses a
package-scoped packed-struct assignment pattern in a package parameter, then
refers to that parameter from a parent module whose packed range is based on an
`int unsigned` parameter. The approved Slang extractor succeeds and retains
the source-shaped assignment pattern. The ordinary route refuses before
instantiation with these results from its refusal census:

```
{"construct":"AssignmentPattern:element","function":"PDesign.packageParams (p6_pkg::P_REC)","message":"'{ a: W'(1), b: W'(2) }","stage":"ordinary"}
{"construct":"cross-check","function":"PDesign.crossCheckFull","message":"localparam 'P_REF': package-scoped parameter 'p6_pkg::P_REC'","stage":"ordinary"}
{"construct":"cross-check","function":"PDesign.crossCheckFull","message":"package parameter 'p6_pkg::P_REC' is not bound: aggregate default shape is unsupported","stage":"ordinary"}
{"construct":"Instantiation:E:unsupported","function":"PDesign.instantiateE2","message":"localparam 'P_REF': package-scoped parameter 'p6_pkg::P_REC'","stage":"ordinary"}
```

The canonical runner reaches the same boundary and exits with

```
ERROR: instantiateE2: localparam 'P_REF': package-scoped parameter 'p6_pkg::P_REC'
```

This is a constant-expression and aggregate-value admission wall under IEEE
1800-2023 §§7.4.1 (assignment patterns), 10.9.2 (constant expressions), and
23.3 (packages and module instantiation). The unsigned parameter range itself
is source-shaped in the envelope, but no canonical value is claimed while the
package aggregate default is refused.

Simulator rows were run on the unmodified source with a depth-4 parent and
known, x, and z input values. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) rejects the assignment pattern at source line 5
with `syntax error` and therefore has no runtime value rows. Xcelium
24.03-s004 accepts and runs the source, producing

```
ROW known0 i_v=00000 o_y=0
ROW ones   i_v=11111 o_y=0
ROW x      i_v=0x000 o_y=x
ROW z      i_v=z0000 o_y=x
```

No admission result is claimed. The next implementation step is to model
package-scoped aggregate constant values and their named assignment-pattern
elements without lowering the source-shaped AST, then rerun these rows.
