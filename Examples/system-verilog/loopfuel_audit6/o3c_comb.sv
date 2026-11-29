// loopfuel-audit6: parameterized INT bound in always_comb uses the exact evaluator
module o3c_comb #(parameter int P = 2147483647) (output logic [31:0] q);
  always_comb begin
    q = 32'd0;
    for (int i = -2147483641; i > P + 1; i--) q = q + 32'd1;
  end
endmodule
