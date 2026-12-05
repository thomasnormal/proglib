// Issue 13 schedule battery (r3 audit (clean-room)): latch transparent on the divided clock, flop on it samples the latch (4.7)
module a53_gc_div_latch(input logic clk, d, output logic q, y);
  logic div = 1'b0;
  always @(posedge clk) div <= ~div;
  always_latch if (div) y = d;
  always @(posedge div) q <= y;
endmodule
