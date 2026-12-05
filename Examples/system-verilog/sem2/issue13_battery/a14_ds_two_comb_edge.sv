// Issue 13 schedule battery (r3 audit (clean-room)): one update of a wakes both combs; g's posedge wakes the flop, which reads the other comb (4.7 race)
module a14_ds_two_comb_edge(input logic a, output logic q, g, y);
  always_comb g = a;
  always_comb y = ~a;
  always @(posedge g) q <= y;
endmodule
