package code_pkg;
  localparam int N=2;
  typedef enum logic [N-1:0] {ZERO=0, ONE=1} code_t;
endpackage
module packed_enum_fixed #(parameter int unsigned N=2)
  (input logic [2*N-1:0] a, output logic y);
  code_pkg::code_t [1:0] pair;
  assign pair=a;
  assign y=^pair;
endmodule
