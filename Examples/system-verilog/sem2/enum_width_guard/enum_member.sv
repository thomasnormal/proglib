module enum_member #(parameter int N = 2)
  (input logic [N-1:0] a, output logic y);
  typedef enum logic [N-1:0] {ZERO = 0, ONE = 1} state_t;
  assign y = (a == ONE);
endmodule
