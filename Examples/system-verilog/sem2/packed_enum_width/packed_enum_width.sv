module packed_enum_width #(parameter int unsigned N=2)
  (input logic [2*N-1:0] a, output logic y);
  typedef enum logic [N-1:0] {ZERO=0, ONE=1} code_t;
  code_t [1:0] pair;
  assign pair=a;
  assign y=^pair;
endmodule
