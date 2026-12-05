// Issue 13 schedule battery (r3 audit (clean-room)): clock into one bit of a vector with two partial drivers
module a35_gw_partsel_driver(input logic clk, a, output logic y, q);
  logic [1:0] v;
  assign v[0] = clk;
  assign v[1] = a;
  always_comb y = v[0] ^ v[1];
  always_ff @(posedge clk) q <= y;
endmodule
