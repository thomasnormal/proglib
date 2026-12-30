// IEEE 1800-2023 §27.4 requires a generate step to make progress.
module generate_step_zero_refuse(output wire [3:0] y);
  for (genvar z = 0; z < 3; z += 0) begin : g_zero
    assign y[z] = 1'b1;
  end
endmodule
