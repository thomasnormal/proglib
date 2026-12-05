// Issue 13 schedule battery (r3 audit (clean-room)): a17 with the divided clock through an assign
module a18_gc_div_assign(input logic clk, d, output logic q, y);
  logic div = 1'b0;
  logic gclk;
  always @(posedge clk) div <= ~div;
  assign gclk = div;
  always_comb y = div ^ d;
  always @(posedge gclk) q <= y;
endmodule
