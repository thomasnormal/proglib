// Issue 13 schedule battery (r3 audit (clean-room)): clock through a memory element
module a33_gw_array_elem(input logic clk, a, output logic y, q);
  logic m [0:1];
  always_comb m[0] = clk;
  always_comb y = m[0] ^ a;
  always_ff @(posedge clk) q <= y;
endmodule
