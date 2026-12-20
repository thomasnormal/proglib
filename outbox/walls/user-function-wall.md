# Procedural user-function call wall

Date: 2026-12-20

The neutral source `user_function.sv` invokes a source-shaped automatic
function from a continuous assignment.

```systemverilog
module user_function(input logic [7:0] a, output logic [7:0] y);
  function automatic logic [7:0] twice(input logic [7:0] x);
    twice = x + x;
  endfunction
  assign y = twice(a);
endmodule
```

The approved Slang extractor accepts the source.  The ordinary refusal census
reports this exact message before canonical instantiation:

```
CallExpression:user-function: extractor supplied a lowered user-function expression; source-shaped E function calls are not admitted
```

The canonical-E runner reaches the same boundary while constructing its
start state:

```
ERROR: canonical E start: unsupported: unsupported expression 'CallExpression:user-function'
```

This is a loader/admission wall for evaluating a source-shaped user-function
call without replacing it with a hand-written expression.  IEEE 1800-2023
§10.4 specifies function-call expressions and §13.4 specifies function
declarations and invocation.  The route must retain the call's argument and
function-body semantics before admitting the design.

The source rows were run with Icarus Verilog 13.0 and Xcelium 24.03-s004.
Both simulators produced the same rows:

```
a=00000000 y=00000000
a=00000001 y=00000010
a=01111111 y=11111110
a=10000000 y=00000000
a=11111111 y=11111110
a=xxxxxxxx y=xxxxxxxx
a=zzzzzzzz y=xxxxxxxx
```

No canonical-E output is claimed because admission stops at the named wall.
