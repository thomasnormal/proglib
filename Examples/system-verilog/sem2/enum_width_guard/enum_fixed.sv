module enum_fixed #(parameter int N = 2)
  (input logic [2:0] a, output logic [2:0] y, output logic eq);
  typedef enum logic [2:0] {ZERO = 0, ONE = 1} state_t;
  state_t state;
  assign state = state_t'(a);
  assign y = state;
  assign eq = (state == ONE);
endmodule
