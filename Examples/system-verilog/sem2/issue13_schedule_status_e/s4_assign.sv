// the same logic as two continuous assignments
module s4_assign(input logic a, b, clk, output logic q);
  logic t, u;
  assign t = a ^ b;
  assign u = ~t;
  always_ff @(posedge clk) q <= u;
endmodule
