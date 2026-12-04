module param_cast_genvar_refuse #(
  parameter int unsigned D = 2,
  localparam int unsigned CW = $clog2(D + 1)
) (
  input logic [CW-1:0] i_idx,
  output logic [D-1:0] o_match
);
  for (genvar k = 0; k < D; k++) begin : g_slot
    assign o_match[k] = (i_idx == CW'(unsigned'(k)));
  end
endmodule
