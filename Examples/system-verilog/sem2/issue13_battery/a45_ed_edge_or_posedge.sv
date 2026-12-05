// Issue 13 schedule battery (r3 audit (clean-room)): event list mixing `edge` and posedge
module a45_ed_edge_or_posedge(input logic t, r, output logic [3:0] c);
  logic [3:0] cnt = 4'd0;
  always @(edge t or posedge r) cnt <= r ? 4'd0 : cnt + 4'd1;
  assign c = cnt;
endmodule
