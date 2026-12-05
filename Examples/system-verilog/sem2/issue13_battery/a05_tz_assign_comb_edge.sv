// Issue 13 schedule battery (r3 audit (clean-room)): assign writes the event source at T0: open (Event:time-zero expected)
module a05_tz_assign_comb_edge(input logic d, output logic q, y, g);
  assign g = 1'b1;
  always_comb y = 1'b1;
  always @(posedge g) q <= y;
endmodule
