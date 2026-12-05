// Issue 13 schedule battery (r3 audit (clean-room)): divided clock from a child, @* reader in the parent
module a55_div(input logic c, output logic o);
  logic t = 1'b0;
  always @(posedge c) t <= ~t;
  assign o = t;
endmodule
module a55_gc_div_child_star(input logic clk, d, output logic q, y);
  logic dc;
  a55_div u(.c(clk), .o(dc));
  always @* y = dc ^ d;
  always @(posedge dc) q <= y;
endmodule
