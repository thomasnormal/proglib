// Issue 13 schedule battery (r3 audit (clean-room)): a14 with the clock through an assign
module a16_ds_assign_comb_edge(input logic a, output logic q, g, y);
  assign g = a;
  always_comb y = ~a;
  always @(posedge g) q <= y;
endmodule
