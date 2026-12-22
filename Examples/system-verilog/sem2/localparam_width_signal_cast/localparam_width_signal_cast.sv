// Source-shaped localparam-width runtime cast, IEEE 1800-2023 §6.24.1.
module localparam_width_signal_cast #(
  parameter int unsigned D = 4
) (
  input  logic                   i_en,
  input  logic [$clog2(D+1)-1:0] i_cnt,
  output logic [$clog2(D+1)-1:0] o_next
);
  localparam int unsigned CW = $clog2(D + 1);
  assign o_next = i_cnt - CW'(i_en);
endmodule
