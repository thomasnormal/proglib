// Issue 13 schedule battery (r3 audit (clean-room)): comb -> @* -> posedge at T0: q=1
module a11_tz_comb_star_posedge(input logic d, output logic q, g);
  logic a0;
  always_comb a0 = 1'b1;
  always @* g = a0;
  always @(posedge g) q <= 1'b1;
endmodule
