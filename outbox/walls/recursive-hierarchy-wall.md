# Recursive hierarchy with unpacked-array child ports wall

Date: 2026-12-20

The neutral source `recursive_hierarchy.sv` recursively instantiates a child
module and carries an unpacked array through the hierarchy.

```systemverilog
module reduce_cell #(parameter int W = 8)(input logic [W-1:0] a, b, c,
  output logic [W-1:0] s, k);
  assign s = a ^ b ^ c;
  assign k = ((a & b) | (a & c) | (b & c)) << 1;
endmodule

module recursive_hierarchy #(parameter int N = 8, parameter int W = 8)
  (input logic [W-1:0] a [0:N-1], output logic [W-1:0] s, k);
  localparam int C = N / 3;
  logic [W-1:0] b [0:(C*2)-1];
  generate
    for (genvar i = 0; i < C; i++) begin : g
      reduce_cell #(.W(W)) u(.a(a[i*3]), .b(a[i*3+1]), .c(a[i*3+2]),
        .s(b[i*2]), .k(b[i*2+1]));
    end
    if (C*2 <= 2) begin : leaf
      assign s = b[0];
      assign k = b[1];
    end else begin : next
      recursive_hierarchy #(.N(C*2), .W(W)) u(.a(b), .s(s), .k(k));
    end
  endgenerate
endmodule
```

The approved Slang extractor accepts the source.  The ordinary refusal census
reports this exact canonical-E boundary:

```
decl 'a': unpacked array storage outside E (UnpackedDecl:memory)
```

The canonical-E runner reaches the same refusal during instantiation:

```
ERROR: instantiateE2: decl 'a': unpacked array storage outside E (UnpackedDecl:memory)
```

IEEE 1800-2023 §§23.3, 23.4, and 27.2 cover module instance port
connections, hierarchical declarations, and generated hierarchy.  The source
is legal, but the ordinary route refuses until unpacked array storage and its
recursive child-port connections are represented in the E memory route.  No
recursive unrolling or source rewrite is used to bypass the wall.

The source was compiled and run with both pinned simulators.  Each row drove
all eight array elements with the displayed value.  The tools reported their
own versions.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) produced:

```
a=00000000 s=00000000 k=00000000
a=00000001 s=00000010 k=00000010
a=11111111 s=11111110 k=11111110
a=xxxxxxxx s=xxxxxxxx k=xxxxxxx0
a=zzzzzzzz s=xxxxxxxx k=xxxxxxx0
```

Xcelium 24.03-s004 produced the same rows:

```
a=00000000 s=00000000 k=00000000
a=00000001 s=00000010 k=00000010
a=11111111 s=11111110 k=11111110
a=xxxxxxxx s=xxxxxxxx k=xxxxxxx0
a=zzzzzzzz s=xxxxxxxx k=xxxxxxx0
```

No canonical-E result is claimed because admission stops at the named wall.
