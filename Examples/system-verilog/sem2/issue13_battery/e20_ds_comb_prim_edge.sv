// Issue 13 schedule battery (issue 13 round 4): one update of a wakes a comb (the clock) and a primitive whose output the flop samples (a14 with a gate)
module e20_ds_comb_prim_edge(input logic a, output logic q, g, output wire y);
  always_comb g = a;
  xor g1(y, a, 1'b1);
  always @(posedge g) q <= y;
endmodule
