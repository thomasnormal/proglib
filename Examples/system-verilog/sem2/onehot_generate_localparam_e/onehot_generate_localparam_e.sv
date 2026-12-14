module onehot_generate_localparam_e #(
    parameter int unsigned p_width = 2
) (
    input  logic [p_width-1:0] i_req,
    output logic [p_width-1:0] o_pick
);
  for (genvar g = 0; g < p_width; g++) begin : g_pick
    localparam int unsigned p_index = g;
    assign o_pick[g] = i_req[g] && (p_index < p_width);
  end
endmodule
