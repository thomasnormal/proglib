# Sized and unsigned localparam battery

This clean-room fixture exercises the exact typed-constant path for three
non-`int` localparams:

```systemverilog
localparam logic [N-1:0] MASK = 'd1;
localparam logic unsigned [3:0] U = 4'd2;
localparam bit [N-1:0] BMASK = 'd4;
```

The `logic [N-1:0]` and `bit [N-1:0]` declarations cover a parameter-sized
packed width; the unsigned `logic` declaration covers an explicit unsigned
packed value. `sv_structure` proves the continuous assignment at `N = 4`, and
the exact instantiation environment records all three values in `IEnv.nvals`
with width 4 and unsigned signedness.

`check.py` runs six rows at `N = 4` and `N = 8` against Icarus Verilog 13.0
and Xcelium 24.03-s004. The expected operation is XOR with `1 ^ 2 ^ 4 = 7`.

Enum-typed localparams remain a loud refusal in the current loader: enum type
tables are populated after localparam binding in the frozen parameter stage.
This battery therefore makes no enum-support claim; it records the supported
sized/typed cases without approximating enum semantics.
