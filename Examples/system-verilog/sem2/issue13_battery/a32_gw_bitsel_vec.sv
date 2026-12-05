// Issue 13 schedule battery (r3 audit (clean-room)): clock into a vector bit by an assign, read by a comb the flop samples
module a32_gw_bitsel_vec(input logic clk, a, output logic y, q);
  logic [1:0] v;
  assign v = {a, clk};
  always_comb y = v[0] ^ v[1];
  always_ff @(posedge clk) q <= y;
endmodule
