// Issue 13 schedule battery (issue 13 round 4): divided clock out of one child into another child's comb (4.7)
module e03_div(input logic c, output logic o);
  logic t = 1'b0;
  always @(posedge c) t <= ~t;
  assign o = t;
endmodule
module e03_rd(input logic g, d, output logic y);
  always_comb y = g ^ d;
endmodule
module e03_hier2_div_child_reader(input logic clk, d, output logic q, y);
  logic dc;
  e03_div u(.c(clk), .o(dc));
  e03_rd r(.g(dc), .d(d), .y(y));
  always @(posedge dc) q <= y;
endmodule
