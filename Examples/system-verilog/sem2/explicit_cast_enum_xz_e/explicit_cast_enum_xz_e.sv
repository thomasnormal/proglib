// Explicit casts around arithmetic over x/z-valued package enum members remain
// a named refusal because the enum value is not a known constant.
package enum_arith_xz_pkg;
  typedef enum logic [7:0] {
    OP_X = 8'hxx,
    OP_Z = 8'hzz,
    OP_A = 8'h10
  } op_e;
endpackage

module explicit_cast_enum_xz_e (
  input logic [3:0] i_op,
  output logic o_x,
  output logic o_z
);
  localparam bit [3:0] P_X = 4'(enum_arith_xz_pkg::OP_X - enum_arith_xz_pkg::OP_A);
  localparam bit [3:0] P_Z = 4'(enum_arith_xz_pkg::OP_Z - enum_arith_xz_pkg::OP_A);
  assign o_x = (i_op == P_X);
  assign o_z = (i_op == P_Z);
endmodule
