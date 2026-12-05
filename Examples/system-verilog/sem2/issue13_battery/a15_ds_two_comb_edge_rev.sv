// Issue 13 schedule battery (r3 audit (clean-room)): a14 with the combs swapped
module a15_ds_two_comb_edge_rev(input logic a, output logic q, g, y);
  always_comb y = ~a;
  always_comb g = a;
  always @(posedge g) q <= y;
endmodule
