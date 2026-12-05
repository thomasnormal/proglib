// Issue 13 schedule battery (issue 13 round 4): c08 built from gate primitives
module e21_mux_prim_clk(input logic c1, c2, sel, d, output logic q, y);
  wire a1, a2, ns, gclk;
  xor n1(ns, sel, 1'b1);
  and x1(a1, c1, sel);
  and x2(a2, c2, ns);
  or  o1(gclk, a1, a2);
  always_comb y = c1 ^ d;
  always_ff @(posedge gclk) q <= y;
endmodule
