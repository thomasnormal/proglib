// Issue 13 schedule battery (issue 13 round 4): divided clock up two levels of ports; parent comb reads it (4.7)
module e01_div(input logic c, output logic o);
  logic t = 1'b0;
  always @(posedge c) t <= ~t;
  assign o = t;
endmodule
module e01_mid(input logic c, output logic o);
  e01_div u(.c(c), .o(o));
endmodule
module e01_hier2_div_comb(input logic clk, d, output logic q, y);
  logic dc;
  e01_mid m(.c(clk), .o(dc));
  always_comb y = dc ^ d;
  always @(posedge dc) q <= y;
endmodule
