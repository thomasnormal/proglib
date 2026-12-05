// Issue 13 schedule battery (r3 audit (clean-room)): two always_comb at T0; one wakes the edge process, which reads the other's target: order among always_comb is open (4.7, 9.2.2.2): q in {x, 1}
module a01_tz_two_comb_edge(input logic d, output logic q, y, g);
  always_comb g = 1'b1;
  always_comb y = 1'b1;
  always @(posedge g) q <= y;
endmodule
