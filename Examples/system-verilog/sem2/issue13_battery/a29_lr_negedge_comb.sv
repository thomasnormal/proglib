// Issue 13 schedule battery (r3 audit (clean-room)): negedge flop beside a comb of the clock
module a29_lr_negedge_comb(input logic clk, a, output logic y, q);
  always_comb y = ~clk & a;
  always_ff @(negedge clk) q <= y;
endmodule
