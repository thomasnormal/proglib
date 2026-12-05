module staged(input logic a, b, clk, output logic q);
  logic t, u;
  always_comb begin
    t = a ^ b;
    u = ~t;
  end
  always_ff @(posedge clk) q <= u;
endmodule
