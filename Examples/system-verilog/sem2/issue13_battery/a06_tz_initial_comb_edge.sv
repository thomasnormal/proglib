// Issue 13 schedule battery (r3 audit (clean-room)): initial writes a comb input; the comb's x->1 on g is after the always started: q=1 either way
module a06_tz_initial_comb_edge(input logic d, output logic q, g);
  logic a0;
  initial a0 = 1'b1;
  always_comb g = a0;
  always @(posedge g) q <= 1'b1;
endmodule
