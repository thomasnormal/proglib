// Issue 13 schedule battery (r3 audit (clean-room)): clock through an always_comb; the input clock is also data of another comb the flop samples (4.7)
module a20_gc_comb_clk_data(input logic clk, a, output logic q, y);
  logic gclk;
  always_comb gclk = clk;
  always_comb y = clk ^ a;
  always_ff @(posedge gclk) q <= y;
endmodule
