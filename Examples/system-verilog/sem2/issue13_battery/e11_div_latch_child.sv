// Issue 13 schedule battery (issue 13 round 4): divided clock into a child latch, its output sampled on that clock (4.7)
module e11_lat(input logic g, d, output logic y);
  always_latch if (g) y = d;
endmodule
module e11_div_latch_child(input logic clk, d, output logic q, y);
  logic t = 1'b0;
  always @(posedge clk) t <= ~t;
  e11_lat l(.g(t), .d(d), .y(y));
  always_ff @(posedge t) q <= y;
endmodule
