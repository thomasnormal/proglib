// Issue 13 schedule battery (r3 audit (clean-room)): comb x->0 then the assign it causes: a negedge after the always started: q=1
module a10_tz_comb_assign_negedge(input logic d, output logic q, g);
  logic a0;
  always_comb a0 = 1'b0;
  assign g = a0;
  always @(negedge g) q <= 1'b1;
endmodule
