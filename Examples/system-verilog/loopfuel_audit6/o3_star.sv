// Parameterized INT loop bound in an always @* process uses canonical exact evaluation.
module o3_star #(parameter int P = 2147483647) (output logic [31:0] q);
  always @* begin
    q = 32'd0;
    for (int i = -2147483641; i > P + 1; i--) q = q + 32'd1;
  end
endmodule
