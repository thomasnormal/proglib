// Issue 13 schedule battery (issue 13 round 4): three-stage ripple; an always @* reads the last stage (4.7)
module e10_ripple3_star(input logic clk, d, output logic y, r);
  logic s0 = 1'b0, s1 = 1'b0, s2 = 1'b0;
  always @(posedge clk) s0 <= ~s0;
  always @(negedge s0) s1 <= ~s1;
  always @(negedge s1) s2 <= ~s2;
  always @* y = s2 ^ d;
  always_ff @(posedge s2) r <= y;
endmodule
