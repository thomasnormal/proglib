// Issue 13 schedule battery (issue 13 round 4): latch-based clock gate with an and primitive; the clock also read as data
module e12_icg_latch_and(input logic clk, en, d, output logic q, y);
  logic en_l;
  wire gclk;
  always_latch if (!clk) en_l = en;
  and g1(gclk, clk, en_l);
  always_comb y = clk ^ d;
  always_ff @(posedge gclk) q <= y;
endmodule
