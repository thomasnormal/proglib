// Construct: parameter-width explicit size cast W'(expr) in a localparam (IEEE 1800-2023 §§6.24.1, 11.2.1).
module param_dep_width_cast_const #(
  parameter int unsigned N = 8
) (
  input  logic [$clog2(N)-1:0] i_a,
  output logic [$clog2(N)-1:0] o_y
);
  localparam int unsigned W = $clog2(N);
  localparam logic [W-1:0] P_ONE = W'(1);
  assign o_y = i_a + P_ONE;
endmodule
