# H45 dynamic unpacked-array target containment

`always @* m[i] = a` and `always @* m[j] = b` write runtime-selected elements
of one unpacked array. The canonical-E evaluator does not implement that
memory target, and previously treated each body as an empty activation,
returning `x` for every output. The parser-native `AssignmentExpression:target`
node is now refused at E admission.

The source is compared with Icarus Verilog 13.0 and Xcelium 24.03-s004 in the
`h45_array_index_alias` case row. Deterministic distinct-index rows are
`(i,j,a,b)=(0,1,1,0) -> (y0,y1)=(1,0)`, `(1,0,1,0) -> (0,1)`, and
`(0,0,1,0) -> (1,1)`. The same-index row is retained as a simulator
comparison where the simulators disagree.
