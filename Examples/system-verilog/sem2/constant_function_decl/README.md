# Typed declaration inside a constant function

This clean-room source declares a typed local variable in an automatic
constant function, assigns it, and returns it to a localparam. IEEE
1800-2023 §§10.4 and 13.4 define the declaration and constant-function
execution. The ordinary route admits the parser-shaped body and computes
`VALUE=8`, so the output receipt reports `y=00001000`.
