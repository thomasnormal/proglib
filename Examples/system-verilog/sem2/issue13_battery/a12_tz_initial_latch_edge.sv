// Issue 13 schedule battery (r3 audit (clean-room)): initial opens a latch; the latch's x->1 is seen: q=1
module a12_tz_initial_latch_edge(input logic d, output logic q, g);
  logic en;
  initial en = 1'b1;
  always_latch if (en) g = 1'b1;
  always @(posedge g) q <= 1'b1;
endmodule
