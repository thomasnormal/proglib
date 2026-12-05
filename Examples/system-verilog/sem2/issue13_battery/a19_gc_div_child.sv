// Issue 13 schedule battery (r3 audit (clean-room)): divider in a child, its output port clocks the parent (clock up a port)
module a19_div(input logic c, output logic o);
  logic t = 1'b0;
  always @(posedge c) t <= ~t;
  assign o = t;
endmodule
module a19_gc_div_child(input logic clk, d, output logic q, y);
  logic dc;
  a19_div u(.c(clk), .o(dc));
  always_comb y = dc ^ d;
  always @(posedge dc) q <= y;
endmodule
