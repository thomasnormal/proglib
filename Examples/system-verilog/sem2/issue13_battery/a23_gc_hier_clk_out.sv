// Issue 13 schedule battery (r3 audit (clean-room)): clock buffered in a child and passed back up a port; clk is data in the parent
module a23_buf(input logic i, output logic o);
  always_comb o = i;
endmodule
module a23_gc_hier_clk_out(input logic clk, a, output logic q, y);
  logic gclk;
  a23_buf u(.i(clk), .o(gclk));
  always_comb y = clk ^ a;
  always_ff @(posedge gclk) q <= y;
endmodule
