// IEEE 1800-2023 §27.4 constant generate steps.
module generate_step_constant_e #(
  parameter integer P = 4,
  parameter integer unsigned U = 3
) (
  output wire add4_hit, output wire sub3_hit, output wire mul2_hit,
  output wire param_hit, output wire signed_hit, output wire unsigned_hit
);
  for (genvar i = 0; i < 16; i += 4) begin : g_add4
    assign add4_hit = 1'b1;
  end
  for (genvar j = 9; j > -1; j -= 3) begin : g_sub3
    assign sub3_hit = 1'b1;
  end
  for (genvar k = 1; k < 16; k = k * 2) begin : g_mul2
    assign mul2_hit = 1'b1;
  end
  for (genvar m = 0; m < 12; m = m + P) begin : g_param
    assign param_hit = 1'b1;
  end
  for (genvar s = 0; s < 8; s = s + P) begin : g_signed
    assign signed_hit = 1'b1;
  end
  for (genvar u = 0; u < 8; u = u + U) begin : g_unsigned
    assign unsigned_hit = 1'b1;
  end
endmodule
