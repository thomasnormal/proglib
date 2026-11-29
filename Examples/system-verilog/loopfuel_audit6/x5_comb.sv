// claim 2: loop bound P + 1 (P = INT_MAX) in always_comb: d + 7
module x5_comb #(parameter int P = 2147483647) (input logic [7:0] d, output logic [31:0] q);
  always_comb begin
    q = 32'(d);
    for (int i = -2147483641; i > P + 1; i--) q = q + 32'd1;
  end
endmodule
