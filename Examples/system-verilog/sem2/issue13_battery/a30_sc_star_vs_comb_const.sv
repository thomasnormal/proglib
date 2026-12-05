// Issue 13 schedule battery (r3 audit (clean-room)): @* has no T0 run (9.2.2.2.2): y1=x until a changes; y2=1 from T0
module a30_sc_star_vs_comb_const(input logic a, output logic y1, y2);
  always @* y1 = a | 1'b1;
  always_comb y2 = a | 1'b1;
endmodule
