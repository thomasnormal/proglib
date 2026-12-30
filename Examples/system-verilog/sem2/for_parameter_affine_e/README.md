# Parameter-bound affine procedural loop

This neutral source uses a procedural `for` loop whose condition is the
source-shaped affine expression `k + 1 < N`. IEEE 1800-2023 §§12.7 and 5.7.1
require the loop test and update to be evaluated on each iteration. The
symbolic envelope retains the loop and canonical E evaluates it at each
parameter point.

Pinned simulator rows (Icarus Verilog 13.0 and Xcelium 24.03-s004) agree for
`N=4` and inputs `00`, `01`, `04`, `a5`, `x5`, and `z5`.
