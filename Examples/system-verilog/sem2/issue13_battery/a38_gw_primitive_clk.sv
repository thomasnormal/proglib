// Issue 13 schedule battery (r3 audit (clean-room)): clock into a gate primitive the flop samples (4.7 race; primitive vs detectors)
module a38_gw_primitive_clk(input logic clk, a, output wire y, output logic q);
  and g1(y, clk, a);
  always_ff @(posedge clk) q <= y;
endmodule
