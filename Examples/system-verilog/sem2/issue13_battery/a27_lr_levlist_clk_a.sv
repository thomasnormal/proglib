// Issue 13 schedule battery (r3 audit (clean-room)): complete level list on the clock and data (4.7 race at the posedge)
module a27_lr_levlist_clk_a(input logic clk, a, output logic y, q);
  always @(clk or a) y = clk & a;
  always_ff @(posedge clk) q <= y;
endmodule
