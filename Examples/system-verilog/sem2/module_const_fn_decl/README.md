# Module-local constant function with a local declaration

This clean-room source exercises IEEE 1800-2023 §§10.4 and 13.4.3: a
module-local automatic constant function declares `int local_value`, assigns
it with a blocking assignment, returns it, and supplies the result to a
`localparam` default.  The source-shaped function body is evaluated at
elaboration; it is not lowered into the caller and runtime function semantics
are unchanged.

The Lean receipt checks the defaults differential, the retained function
count, and the elaborated output value.  The simulator receipt has one row
matching on Icarus Verilog 13.0 and Xcelium 24.03-s004.
