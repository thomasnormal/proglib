// A zero-parameter module with a nested generate-for loop exceeding the
// canonical surface fuel (IEEE 1800-2023 §27.4).
module gen_fuel_0param_demo (
  input  logic [143:0] i_a,
  output logic [143:0] o_y
);
  for (genvar g = 0; g < 2; g++) begin : g_grp
    for (genvar k = 0; k < 72; k++) begin : g_lane
      assign o_y[g * 72 + k] = i_a[g * 72 + k];
    end
  end
endmodule
