# Constant function with a procedural loop in a parameter default

This clean-room source exercises IEEE 1800-2023 §13.4.3: a package-qualified
automatic constant function has a local variable and a procedural `for` loop,
then supplies its result as a module parameter default.  The elaborated value
is therefore part of the ordinary parameter environment; `sv_structure` does
not require the function body to be a single return expression.  Runtime
function calls in process expressions remain on the separate source-shaped
function route.

The envelope regenerates byte-identically.  The Lean receipt checks that
`count_width(8)` fixes the output width at 8, and the simulator receipt has one
row matching on Icarus Verilog 13.0 and Xcelium 24.03-s004.
