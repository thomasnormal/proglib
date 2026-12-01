// Parameters set both packed dimensions; generate-loop element writes.
module pea_param #(parameter int N = 2, parameter int W = 3)
                  (input logic [N-1:0][W-1:0] i_a,
                   output logic [N-1:0][W-1:0] o_y,
                   output logic [N-1:0][W-1:0] o_z);
  assign o_y[0] = i_a[N-1];
  assign o_y[N-1] = i_a[0];
  for (genvar g = 0; g < N; g++) begin : gz
    assign o_z[g] = i_a[g] + 1'b1;
  end
endmodule
