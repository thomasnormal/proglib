// Issue 13 schedule battery (r3 audit (clean-room)): clock into a concatenation target of a comb
module a36_gw_concat_lhs(input logic clk, a, output logic y, z, q);
  always_comb {y, z} = {clk ^ a, a};
  always_ff @(posedge clk) q <= y;
endmodule
