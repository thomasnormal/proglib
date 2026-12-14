// Unbased-unsized literal ('0) inside a comparison within a localparam
// concatenation (IEEE 1800-2023 §§5.7.1, 11.2.1).
module unbased_fill_const_demo #(
  parameter logic [3:0] LIM = 4'd2
) (
  input  logic [1:0] i_a,
  output logic [1:0] o_y
);
  localparam logic [1:0] P_MASK = {LIM == 4'd1, LIM == '0};
  assign o_y = i_a ^ P_MASK;
endmodule
