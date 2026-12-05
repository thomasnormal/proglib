// Issue 13 schedule battery (issue 13 round 4): divided clock into a child's always @*, sampled on that clock
module e16_rd(input logic g, d, output logic y);
  always @* y = g ^ d;
endmodule
module e16_div_star_child(input logic clk, d, output logic q, y);
  logic t = 1'b0;
  always @(posedge clk) t <= ~t;
  e16_rd r(.g(t), .d(d), .y(y));
  always_ff @(posedge t) q <= y;
endmodule
