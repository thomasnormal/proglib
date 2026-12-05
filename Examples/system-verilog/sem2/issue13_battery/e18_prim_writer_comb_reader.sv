// Issue 13 schedule battery (issue 13 round 4): a primitive writes the raced signal from the clock; a comb reads it; the flop samples (4.7)
module e18_prim_writer_comb_reader(input logic clk, a, b, output logic q, y);
  wire t;
  xor g1(t, a, clk);
  always_comb y = t ^ b;
  always_ff @(posedge clk) q <= y;
endmodule
