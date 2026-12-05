// Issue 13 schedule battery (r3 audit (clean-room)): divided clock's NBA update wakes the flop on it and a comb it samples (4.7 race)
module a17_gc_div_comb(input logic clk, d, output logic q, y);
  logic div = 1'b0;
  always @(posedge clk) div <= ~div;
  always_comb y = div ^ d;
  always @(posedge div) q <= y;
endmodule
