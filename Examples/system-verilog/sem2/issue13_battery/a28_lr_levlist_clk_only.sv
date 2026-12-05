// Issue 13 schedule battery (r3 audit (clean-room)): incomplete level list on the clock only (4.7 race)
module a28_lr_levlist_clk_only(input logic clk, a, output logic y, q);
  always @(clk) y = clk ^ a;
  always_ff @(posedge clk) q <= y;
endmodule
