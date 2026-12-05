// Issue 13 schedule battery (issue 13 round 4): the clock into an or primitive the flop samples (a38 with or)
module e05_prim_or_reader(input logic clk, a, output wire y, output logic q);
  or g1(y, clk, a);
  always_ff @(posedge clk) q <= y;
endmodule
