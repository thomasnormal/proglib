// Issue 13 schedule battery (r3 audit (clean-room)): latch-based clock gate (ICG): standard clean gating
module a26_gc_icg_latch(input logic clk, en, d, output logic q);
  logic en_l;
  logic gclk;
  always_latch if (!clk) en_l = en;
  assign gclk = clk & en_l;
  always_ff @(posedge gclk) q <= d;
endmodule
