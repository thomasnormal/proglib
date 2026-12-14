# Signed-32-bit loop-boundary refusal

This neutral wall covers a legal `for` loop whose signed 32-bit `int` iterator increments from `32'sh7fffffff` to `32'sh80000000`. IEEE 1800-2023 §§5.7.1 and 6.11 require the exact 32-bit behavior; canonical E refuses the route until its bounded and exact evaluators agree. Icarus Verilog 13.0 and Xcelium 24.03-s004 both compile the source, but their bounded executions do not terminate because the wrapped iterator keeps the loop condition true. The receipt therefore claims no value rows, only the exact refusal and bounded nontermination evidence.
