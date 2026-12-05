// Issue 13 schedule battery (r3 audit (clean-room)): a49 with b0's comb before g's
module a50_tz_comb_glitch_edge_rev(input logic d, output logic [3:0] c, output logic g);
  logic a0, b0;
  logic [3:0] cnt = 4'd0;
  always_comb a0 = 1'b1;
  always_comb b0 = a0;
  always_comb g = a0 & (b0 !== 1'b1);
  always @(posedge g) cnt <= cnt + 4'd1;
  assign c = cnt;
endmodule
