// Issue 13 schedule battery (r3 audit (clean-room)): primitive and a level list woken by one update (level-level shape with a primitive writer)
module b83b_prim_levlevel(input logic clk, a, b, output wire t, output logic y, q);
  and g1(t, a, b);
  always @(t or a) y = t ^ a;
  always_ff @(posedge clk) q <= y;
endmodule
