module for_parameter_affine_e #(parameter int N = 4) (
  input logic [7:0] a,
  output logic y
);
  always_comb begin
    y = 1'b0;
    for (int unsigned k = 0; k + 1 < N; k++) begin
      y = y | a[k];
    end
  end
endmodule
