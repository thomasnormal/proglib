// Issue 13 schedule battery (r3 audit (clean-room)): a01 with the two always_comb swapped
module a02_tz_two_comb_edge_rev(input logic d, output logic q, y, g);
  always_comb y = 1'b1;
  always_comb g = 1'b1;
  always @(posedge g) q <= y;
endmodule
