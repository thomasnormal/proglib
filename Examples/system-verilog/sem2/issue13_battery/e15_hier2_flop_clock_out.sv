// Issue 13 schedule battery (issue 13 round 4): toggle clock up two levels through internal assignments; @* reads it
module e15_tog(input logic c, output logic o);
  logic t = 1'b0;
  always @(posedge c) t <= ~t;
  assign o = t;
endmodule
module e15_mid(input logic c, output logic o);
  logic m;
  e15_tog u(.c(c), .o(m));
  assign o = m;
endmodule
module e15_hier2_flop_clock_out(input logic clk, d, output logic q, y);
  logic dc;
  e15_mid u(.c(clk), .o(dc));
  always @* y = dc ^ d;
  always @(posedge dc) q <= y;
endmodule
