// Runtime parameter-sized casts over a fixed member slice stay loud until
// the evaluator carries the instantiated cast width (IEEE 1800-2023 §6.24.1).
module runtime_param_width_cast_refuse #(parameter int W = 2) (
  input logic [7:0] i_off,
  output logic [W-1:0] o_y
);
  localparam int AW = W;
  assign o_y = AW'(i_off[7:6]);
endmodule
