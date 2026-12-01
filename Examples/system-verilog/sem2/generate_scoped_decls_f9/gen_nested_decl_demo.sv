// Clean-room reproducer for Family F9 (Wall 25 + GenerateDecl:instance-name):
// declarations inside generate-if nested in generate-for, and unpacked memory
// arrays declared inside generate-if (IEEE 1800-2023 §§7.4.2, 27.4, 27.5).

// 9a: declaration inside generate-if nested in generate-for -> GenerateDecl:instance-name
module gen_nested_decl_demo #(
  parameter int unsigned N    = 2,
  parameter bit          MODE = 1'b0
) (
  input  logic [N-1:0] i_a,
  output logic [N-1:0] o_y
);
  for (genvar i = 0; i < N; i++) begin : g_row
    if (MODE == 1'b0) begin : g_m0
      logic tmp;
      assign tmp    = i_a[i];
      assign o_y[i] = tmp;
    end else begin : g_m1
      assign o_y[i] = ~i_a[i];
    end
  end
endmodule
