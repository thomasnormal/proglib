// Issue 13 schedule battery (r3 audit (clean-room)): a20 with always @* instead of always_comb
module a54_gc_star_clk_data(input logic clk, a, output logic q, y);
  logic gclk;
  always @* gclk = clk;
  always @* y = clk ^ a;
  always_ff @(posedge gclk) q <= y;
endmodule
