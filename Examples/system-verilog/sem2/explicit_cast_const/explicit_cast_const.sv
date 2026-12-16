// Construct: explicit int'(enum_member) cast in a localparam of a parameterized module (IEEE 1800-2023 §§6.19, 6.24.1, 11.2.1).
package enum_cast_pkg;
  typedef enum logic [2:0] {
    ST_IDLE = 3'd0,
    ST_RUN  = 3'd1,
    ST_DONE = 3'd4
  } state_e;
endpackage

module explicit_cast_const_demo #(
  parameter int unsigned ID = 0
) (
  input  logic [4:0] i_a,
  output logic [4:0] o_y
);
  localparam int unsigned PW = int'(enum_cast_pkg::ST_DONE) + 1;
  logic [PW-1:0] vec;
  assign vec = i_a ^ PW'(ID);
  assign o_y = vec;
endmodule
