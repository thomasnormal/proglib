// Issue 13 schedule battery (issue 13 round 4): clock = continuous assignment of a flop output; a comb reads the flop output
module e07_assign_flop_out_clk(input logic clk, d, output logic q, y);
  logic t = 1'b0;
  logic gclk;
  always @(posedge clk) t <= ~t;
  assign gclk = t;
  always_comb y = t ^ d;
  always_ff @(posedge gclk) q <= y;
endmodule
