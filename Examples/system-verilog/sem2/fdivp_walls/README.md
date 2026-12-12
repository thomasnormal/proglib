# fdivp loader walls

This clean-room packet records the three first walls measured on the
parametric floating-point-divider shape reported by the svGolf lead.  The
sources are intentionally small reproductions; the upstream design is not
rewritten here.

`fdivp_sized_localparam.sv` has a sized value localparam whose initializer is
an integer expression and whose width is symbolic.  The extractor retains the
envelope, but `load_design_sv2` refuses it with
`localparam 'KOV': unsupported node 'ConversionExpression:width' in a constant
context`.

`fdivp_generate_localdecl.sv` has a generate-local `localparam` and two local
variables in each generate scope.  Instantiation succeeds, while each
generated declaration and the assignments that target those undeclared local
names remain named `Process2.unsupported` nodes (`GenerateDecl:LocalParam`,
`GenerateDecl:Var`, and `Assign`).  The source rows still produce `00` and
`a5` for zero and pattern inputs.

`fdivp_large_pow.sv` has `2**W` in a constant context with `W=8193`.  The
bounded constant evaluator refuses the envelope with
`localparam 'K': '**' exponent above 4096 in a constant context`.  Both
simulators still produce the measured `00` row, but no E result is claimed.
The refusal keeps the model from silently wrapping a large constant to a
different value.

`check.py` regenerates all three envelopes byte-for-byte, checks the exact
sized-localparam and large-power loader refusals and generated-process nodes
in Lean, and compares source rows against Icarus Verilog 13.0 and
readiness-gated Xcelium 24.03-s004.  The large-power simulator row is
reported without an E comparison because E refuses it.
