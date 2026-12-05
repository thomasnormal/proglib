// Issue 13 schedule battery (issue 13 round 4): two-stage ripple counter; a comb reads both stages (4.7)
module e09_ripple2_comb(input logic clk, d, output logic q0, q1, y, r);
  logic s0 = 1'b0, s1 = 1'b0;
  always @(posedge clk) s0 <= ~s0;
  always @(negedge s0) s1 <= ~s1;
  assign q0 = s0;
  assign q1 = s1;
  always_comb y = s0 ^ s1 ^ d;
  always_ff @(posedge s1) r <= y;
endmodule
