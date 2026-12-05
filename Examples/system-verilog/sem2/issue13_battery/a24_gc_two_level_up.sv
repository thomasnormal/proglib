// Issue 13 schedule battery (r3 audit (clean-room)): clock down two levels and back up as a clock
module a24_leaf(input logic i, output logic o);
  always_comb o = i;
endmodule
module a24_mid(input logic ii, output logic oo);
  a24_leaf l(.i(ii), .o(oo));
endmodule
module a24_gc_two_level_up(input logic clk, a, output logic q, y);
  logic gclk;
  a24_mid m(.ii(clk), .oo(gclk));
  always_comb y = clk ^ a;
  always_ff @(posedge gclk) q <= y;
endmodule
