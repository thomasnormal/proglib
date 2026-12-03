# Constant-evaluation family

The constant-evaluation family covers parser-shaped expressions and function
statements used in elaboration contexts. The evaluator follows the source AST
and the IEEE 1800-2023 rules for constant expressions in §§11.2, 11.6, and
11.8. A constant function uses the statement restrictions in §13.4.3 and its
declaring package scope under §26.2. The ingestion envelope retains a function
body as statements and does not inline a call into its caller.

## Ordered family plan

| order | source shape | fixture | status |
|---:|---|---|---|
| 1 | unbased-unsized literal in a constant context | `Examples/system-verilog/sem2/unbased_literal_constant/` | admitted |
| 2 | packed-array member chain in a constant context | `Examples/system-verilog/sem2/packed_chain_constant/` | admitted |
| 3 | part-select base at `initial` | `Examples/system-verilog/sem2/initial_partselect/` | admitted |
| 4 | typed declaration inside a constant function | `current_0241/constant_function_decl.sv` | queued |
| 5 | package function with a local and bounded loop in a parameter default | `wall_function_constant_context.sv` | receipt admitted |

The fifth fixture is the downstream wall from the 2026-12-03 handoff. Its
function call evaluates to seven, giving a seven-bit `q`. The receipt covers
the default unknown value before the first edge and zero after that edge with
Icarus Verilog 13.0 and Xcelium 24.03-s004.

## Test inventory

Every family row needs a parser-preserving envelope, an ordinary-route
admission or named refusal, and simulator rows for the defined values. The
package-function row is `Examples/system-verilog/sem2/wall_function_constant_context/`.
The remaining row stays queued until its own evaluator case and
four-state boundary rows are implemented. The unbased-unsized row is admitted
through the existing function evaluator, with its four-bit context retained
by the localparam declaration.
