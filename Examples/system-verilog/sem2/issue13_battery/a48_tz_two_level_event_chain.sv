// Issue 13 schedule battery (r3 audit (clean-room)): T0 comb edge -> NBA -> second edge in the same slot: q=1
module a48_tz_two_level_event_chain(input logic d, output logic q, h, g);
  always_comb g = 1'b1;
  always @(posedge g) h <= 1'b1;
  always @(posedge h) q <= 1'b1;
endmodule
