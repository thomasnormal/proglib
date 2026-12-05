// Issue 13 schedule battery (issue 13 round 4): ripple counter, the first stage exported by an assignment and read by @*
module e22_ripple_assign_star(input logic clk, d, output logic y, r, w);
  logic s0 = 1'b0, s1 = 1'b0;
  always @(posedge clk) s0 <= ~s0;
  always @(negedge s0) s1 <= ~s1;
  assign w = s0;
  always @* y = w ^ s1 ^ d;
  always_ff @(posedge s1) r <= y;
endmodule
