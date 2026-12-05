// Issue 13 schedule battery (r3 audit (clean-room)): a gate primitive with constant inputs drives an event source at T0: open like a continuous assignment (4.7, 28.x); does any detector name it?
module b83c_prim_const_evsrc(input logic d, output wire g, output logic q);
  and g1(g, 1'b1, 1'b1);
  always @(posedge g) q <= 1'b1;
endmodule
