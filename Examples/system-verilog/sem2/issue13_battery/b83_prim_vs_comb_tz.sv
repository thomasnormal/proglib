// Issue 13 schedule battery (r3 audit (clean-room)): a primitive in the time-zero chain (primitive invisible to detectors?)
module b83_prim_vs_comb_tz(input logic d, output wire g, output logic q, y);
  logic one;
  always_comb one = 1'b1;
  always_comb y = 1'b1;
  buf b1(g, one);
  always @(posedge g) q <= y;
endmodule
