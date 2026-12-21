# Continuous assignment to a multi-statement function with a while loop

This neutral reproducer follows IEEE 1800-2023 §13.4 for an automatic
function and §§12.7.1 and 12.7.4 for procedural loops. A continuous
assignment calls a function with local variables, sequential assignments, and
a `while` loop.

The approved extractor retains the function and its statements node for node.
Canonical E currently refuses at execution with
`Statement:WhileLoopStatement` because the runtime function-body evaluator does
not yet model this loop family. This is a loud loader wall. No value is claimed
for E.

The checker compares eight rows with Icarus Verilog 13.0, including known, x,
and z inputs. It attempts the same rows on Xcelium 24.03-s004 and reports an
oracle result only when that simulator completes.
