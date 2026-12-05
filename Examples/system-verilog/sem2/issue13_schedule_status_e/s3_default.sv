// default-then-override on the shared signal
module s3_default(input logic a, b, clk, output logic q);
  logic u;
  always_comb begin
    u = 1'b1;
    if (a ^ b) u = 1'b0;
  end
  always_ff @(posedge clk) q <= u;
endmodule
