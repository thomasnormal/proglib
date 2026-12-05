# Fixed-width logic localparam fixture

This clean-room fixture covers a sized packed `logic` `localparam` used as a
constant in a continuous assignment:

```systemverilog
localparam logic [3:0] OP = 4'd1;
assign y = a ^ OP;
```

`sv_structure` accepts the design. The constant is carried through the exact
`IEnv.nvals` path with its declared width and signedness; it is not coerced to
the affine signed-32 parameter view. The structural/equation proof therefore
preserves the SystemVerilog self-determined width of the XOR operand.

The differential rows in `check.py` are pinned against Icarus Verilog 13.0 and
Xcelium 24.03-s004:

```text
ROW a=0  y=0001
ROW a=15 y=1110
```

The generated envelope is kept in sync with the approved Slang frontend; the
source is intentionally unchanged.
