// Issue 13 schedule battery (r3 audit (clean-room)): always_comb -> primitive -> posedge at T0: q=1 (deterministic)
module b83d_prim_from_comb_evsrc(input logic d, output wire g, output logic q);
  logic one;
  always_comb one = 1'b1;
  and g1(g, one, one);
  always @(posedge g) q <= 1'b1;
endmodule
