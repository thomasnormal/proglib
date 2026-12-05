// Issue 13 schedule battery (r3 audit (clean-room)): `edge` of a comb output: x->0 0->1 1->x x->0 0->z z->1 1->z edges, z->x not
module a44_ed_edge_internal(input logic a, output logic [3:0] c, output logic g);
  logic [3:0] cnt = 4'd0;
  always_comb g = a;
  always @(edge g) cnt <= cnt + 4'd1;
  assign c = cnt;
endmodule
