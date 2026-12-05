// Issue 13 schedule battery (r3 audit (clean-room)): x->z is no edge (9.4.2 Table 9-2) but a value change: q=x, y=1
module a07_tz_comb_to_z(input logic d, output logic q, y, g);
  always_comb g = 1'bz;
  always @(posedge g) q <= 1'b1;
  always @(g) y = 1'b1;
endmodule
