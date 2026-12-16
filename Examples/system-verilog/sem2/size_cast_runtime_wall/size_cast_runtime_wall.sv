// Construct: fixed-localparam width cast W'(expr) inside a runtime continuous assignment (IEEE 1800-2023 §6.24.1).
module size_cast_runtime_wall (
  input  logic [15:0] i_base,
  input  logic [3:0]  i_off,
  output logic [15:0] o_sum
);
  localparam int unsigned CAST_W = 16;
  logic [CAST_W-1:0] sum_w;
  assign sum_w = i_base + CAST_W'(i_off);
  assign o_sum = sum_w;
endmodule
