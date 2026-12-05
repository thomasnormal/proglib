// Issue 13 schedule battery (issue 13 round 4): gated clock from an and primitive; the input clock also read as data (4.7)
module e04_prim_and_gclk(input logic clk, en, d, output logic q, y);
  wire gclk;
  and g1(gclk, clk, en);
  always_comb y = clk ^ d;
  always @(posedge gclk) q <= y;
endmodule
