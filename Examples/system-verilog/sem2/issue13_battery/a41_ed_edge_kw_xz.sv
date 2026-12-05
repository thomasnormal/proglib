// Issue 13 schedule battery (r3 audit (clean-room)): edge on 0->x x->1 1->z z->0 0->x, none on x->z, z->1 an edge: c=1 2 3 4 5 5 6
module a41_ed_edge_kw_xz(input logic t, output logic [3:0] c);
  logic [3:0] cnt = 4'd0;
  always @(edge t) cnt <= cnt + 4'd1;
  assign c = cnt;
endmodule
