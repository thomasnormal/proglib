// Issue 13 schedule battery (r3 audit (clean-room)): a20 with the combs swapped
module a21_gc_comb_clk_data_rev(input logic clk, a, output logic q, y);
  logic gclk;
  always_comb y = clk ^ a;
  always_comb gclk = clk;
  always_ff @(posedge gclk) q <= y;
endmodule
