// Unbased-unsized literals use the surrounding expression width in a
// constant comparison (IEEE 1800-2023 §§5.7.1, 11.4.5).
module unbased_fill_const_e #(
  parameter logic [3:0] LIM = 4'd2
) (
  input  logic [1:0] i_a,
  output logic [1:0] o_y
);
  localparam logic [1:0] P_MASK = {LIM == 4'd1, LIM == '0};
  assign o_y = i_a ^ P_MASK;
endmodule
