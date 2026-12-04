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
| 4 | typed declaration inside a constant function | `Examples/system-verilog/sem2/constant_function_decl/` | admitted |
| 5 | package function with a local and bounded loop in a parameter default | `wall_function_constant_context.sv` | receipt admitted |
| 6 | scalar package parameter with a parameter-dependent packed width | `Examples/system-verilog/sem2/package_param_dependent_width_e/` | admitted |
| 7 | fixed-width reduction in a localparam constant expression | `Examples/system-verilog/sem2/constant_reduction/` | admitted |

The fifth fixture is the downstream wall from the 2026-12-03 handoff. Its
function call evaluates to seven, giving a seven-bit `q`. The receipt covers
the default unknown value before the first edge and zero after that edge with
Icarus Verilog 13.0 and Xcelium 24.03-s004.

On 2026-12-04, the handoff source was compared byte-for-byte with the
checked-in fixture and its receipt was rerun with
`python3 Examples/system-verilog/sem2/wall_function_constant_context/check.py`.
The ordinary route loaded it with `WIDTH=7`, and both pinned simulators
matched the two before/after-clock rows.

The sixth fixture covers package declaration-order binding in a minimal
source-shaped form. `KEY` keeps `[WIDTH-1:0]` in the envelope, and the ordinary
binder resolves `WIDTH` before evaluating the qualified value under §6.20.2.
Its explicit three-row receipt and eight batch rows agree with Icarus Verilog
13.0 and Xcelium 24.03-s004.

The seventh fixture covers a reduction whose operand has a fixed four-bit
declared width. The evaluator computes the reduction on that parser-shaped
operand and converts the one-bit result at the localparam's context width,
following IEEE 1800-2023 §§11.4.7 and 6.20. Icarus Verilog 13.0 and Xcelium
24.03-s004 both report `y=1`.

## Test inventory

Every family row needs a parser-preserving envelope, an ordinary-route
admission or named refusal, and simulator rows for the defined values. The
package-function row is `Examples/system-verilog/sem2/wall_function_constant_context/`.
All four previously queued rows now have ordinary-route receipts. The
remaining work is to extend their boundary rows and generalize the evaluator
where needed, with the package-function row providing the family baseline.
Each row stays source-shaped and uses the parser's node directly. Their
receipts cover defined simulator values, including unknown and high-impedance
stimulus where the source exposes it.
