# Parameter-dependent declarations and string parameter bounds

The 0241bfaa wall census exposes two distinct shapes under the unbound-
parameter label. Typed integral parameters used in packed or unpacked bounds
are loader binding cases. The clean-room `unsigned_bound_e` family exercises
those values and is admitted after `exactIntVal?` preserves declared width and
signedness. The current `unbound_parameter.sv` receipt is different. It uses a
typed string parameter in a ternary packed range.

IEEE 1800-2023 §§6.20 and 7.4 require the string default and the comparison
against `"on"` to be elaborated before the packed declaration is sized. The
parser-native envelope records the string parameter's default as a 16-bit
literal and marks the comparison's string-literal operand as
`Syntax:StringLiteralExpression`. The symbolic expression vocabulary has no
string-literal `PExpr` case, so canonical E currently reaches the ordinary
`InvalidExpression`/unbound-parameter boundary. This is a missing constant
expression construct, not an integral `IEnv.exactIntVal?` lookup regression.

The ordinary route must preserve the parameter declaration and comparison as
AST nodes. A future repair needs a source-shaped string constant value in the
constant evaluator, exact string comparison semantics, and a refinement from
that value to the packed range width. It must cover the default `"on"`, an
override selecting the other branch, empty and multi-character strings, and
four-state rejection where the language disallows an unknown string bit. Rows
must run against Icarus Verilog 13.0 and Xcelium Verilog 24.03-s004.

This lane owns the loader diagnosis and the integral-bound family. The string
literal evaluator is a semantics request to ls-sv. No implementation here
should approximate the comparison by treating the string as an integer or
rewrite the source into a numeric parameter.
