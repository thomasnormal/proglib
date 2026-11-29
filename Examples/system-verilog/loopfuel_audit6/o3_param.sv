// F3: a parameter reference remains an INT-class constant expression.
module o3_param #(parameter int P = 2147483647) (input logic clk, output logic [31:0] q);
  logic [31:0] c;
  always_ff @(posedge clk) begin
    c = 32'd0;
    for (int i = -2147483641; i > P + 1; i--) c = c + 32'd1;
    q <= c;
  end
endmodule
