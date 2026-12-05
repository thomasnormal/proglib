// Issue 13 schedule battery (r3 audit (clean-room)): `edge` sees the T0 comb x->1 (a posedge): c=1
module a09_tz_comb_edge_kw(input logic d, output logic [3:0] c, output logic g);
  logic [3:0] cnt = 4'd0;
  always_comb g = 1'b1;
  always @(edge g) cnt <= cnt + 4'd1;
  assign c = cnt;
endmodule
