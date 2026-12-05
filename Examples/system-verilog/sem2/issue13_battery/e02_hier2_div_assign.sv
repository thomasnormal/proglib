// Issue 13 schedule battery (issue 13 round 4): c01 with a continuous assignment reader
module e02_div(input logic c, output logic o);
  logic t = 1'b0;
  always @(posedge c) t <= ~t;
  assign o = t;
endmodule
module e02_mid(input logic c, output logic o);
  e02_div u(.c(c), .o(o));
endmodule
module e02_hier2_div_assign(input logic clk, d, output logic q, y);
  logic dc;
  e02_mid m(.c(clk), .o(dc));
  assign y = dc ^ d;
  always @(posedge dc) q <= y;
endmodule
