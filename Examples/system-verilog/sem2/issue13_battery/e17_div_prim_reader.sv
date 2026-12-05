// Issue 13 schedule battery (issue 13 round 4): divided clock read by an xor primitive the flop samples (primitive reader)
module e17_div_prim_reader(input logic clk, d, output logic q, output wire y);
  logic t = 1'b0;
  always @(posedge clk) t <= ~t;
  xor g1(y, t, d);
  always_ff @(posedge t) q <= y;
endmodule
