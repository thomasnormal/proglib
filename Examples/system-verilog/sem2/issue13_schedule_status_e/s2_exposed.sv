// the shared signal u takes an intermediate value before its final one
module s2_exposed(input logic a, b, clk, output logic q);
  logic t, u;
  always_comb begin
    t = a ^ b;
    u = a;
    u = ~t;
  end
  always_ff @(posedge clk) q <= u;
endmodule
