// Issue 13 schedule battery (r3 audit (clean-room)): latch wakes the edge process at T0, comb writes what it reads: q in {x, 0}
module a03_tz_latch_comb_edge(input logic d, output logic q, y, g);
  logic en = 1'b1;
  always_latch if (en) g = 1'b1;
  always_comb y = 1'b0;
  always @(posedge g) q <= y;
endmodule
