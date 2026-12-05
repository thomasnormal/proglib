// Issue 13 schedule battery (issue 13 round 4): clock through two xor-with-1 primitives; the input clock also read as data
module e06_prim_not_chain_clk(input logic clk, d, output logic q, y);
  wire n1, n2;
  xor g1(n1, clk, 1'b1);
  xor g2(n2, n1, 1'b1);
  always_comb y = clk ^ d;
  always @(posedge n2) q <= y;
endmodule
