// Construct: fixed-localparam width cast W'(expr) inside a runtime continuous assignment (IEEE 1800-2023 §6.24.1).
module size_cast_fn_runtime (
  input  logic [15:0] i_base,
  input  logic [3:0]  i_off,
  output logic [15:0] o_sum
);
  localparam int unsigned W = 16;
  logic [W-1:0] sum_w;
  assign sum_w = i_base + W'(i_off);
  assign o_sum = sum_w;
endmodule
