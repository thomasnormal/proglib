# Package assignment-pattern constant refusal

This neutral source uses the IEEE 1800-2023 §10.9.2 named assignment-pattern
form in a packed-struct package localparam. The approved symbolic envelope is
retained, but canonical E refuses the exact
`AssignmentPattern:element` constant-context node while binding the package
parameter. This receipt claims no ordinary E value.

Icarus Verilog 13.0 refuses the faithful typed package assignment-pattern
syntax. Xcelium 24.03-s004 executes four source rows (`0`, `1`, `x`, and `z`)
as `00000000`, `00010010`, `000x00x0`, and `000x00x0`; those rows are source
oracle evidence only because canonical E refuses the construct.
