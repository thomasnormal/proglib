// Explicit size casts around arithmetic over package enum constants
// (IEEE 1800-2023 §§6.24.1, 11.6, 11.8).
package enum_arith_pkg;
  typedef enum logic [7:0] {
    OP_A = 8'h10,
    OP_B = 8'h13
  } op_e;
endpackage

module explicit_cast_enum_arith (
  input logic [3:0] i_op,
  output logic o_delta,
  output logic o_negative
);
  localparam bit [3:0] P_DELTA = 4'(enum_arith_pkg::OP_B - enum_arith_pkg::OP_A);
  localparam bit [3:0] P_NEGATIVE = 4'(enum_arith_pkg::OP_A - enum_arith_pkg::OP_B);
  assign o_delta = (i_op == P_DELTA);
  assign o_negative = (i_op == P_NEGATIVE);
endmodule
