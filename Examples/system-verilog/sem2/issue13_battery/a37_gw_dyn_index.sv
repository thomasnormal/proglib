// Issue 13 schedule battery (r3 audit (clean-room)): clock selected by a dynamic index
module a37_gw_dyn_index(input logic clk, a, s, output logic y, q);
  logic [1:0] v;
  assign v = {clk, a};
  always_comb y = v[s];
  always_ff @(posedge clk) q <= y;
endmodule
