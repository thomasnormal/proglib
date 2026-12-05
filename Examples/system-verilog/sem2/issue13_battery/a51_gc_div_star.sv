// Issue 13 schedule battery (r3 audit (clean-room)): the divided clock's NBA update wakes the flop on it and an @* it samples (4.7 race)
module a51_gc_div_star(input logic clk, d, output logic q, y);
  logic div = 1'b0;
  always @(posedge clk) div <= ~div;
  always @* y = div ^ d;
  always @(posedge div) q <= y;
endmodule
