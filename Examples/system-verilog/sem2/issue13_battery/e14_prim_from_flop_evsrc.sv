// Issue 13 schedule battery (issue 13 round 4): flop output through an and primitive clocks a flop that samples a comb of it
module e14_prim_from_flop_evsrc(input logic clk, d, output logic q, y);
  logic t = 1'b0;
  wire gclk;
  always @(posedge clk) t <= ~t;
  and g1(gclk, t, 1'b1);
  always_comb y = t ^ d;
  always @(posedge gclk) q <= y;
endmodule
