// Issue 13 schedule battery (issue 13 round 4): a primitive's time-zero evaluation vs the always reaching @(posedge g)
module e13_prim_const_or_evsrc(input logic d, output logic q);
  wire g;
  or g1(g, 1'b0, 1'b1);
  always @(posedge g) q <= 1'b1;
endmodule
