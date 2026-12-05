// Issue 13 schedule battery (r3 audit (clean-room)): a51 with a continuous assignment reading the divided clock
module a52_gc_div_assign_data(input logic clk, d, output logic q, y);
  logic div = 1'b0;
  always @(posedge clk) div <= ~div;
  assign y = div ^ d;
  always @(posedge div) q <= y;
endmodule
