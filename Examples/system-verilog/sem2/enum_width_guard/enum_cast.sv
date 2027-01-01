module enum_cast #(parameter int N = 3)
  (input logic [2:0] a, output logic [2:0] y);
  typedef enum logic [N-1:0] {ZERO = 0, ONE = 1} state_t;
  state_t state;
  assign state = state_t'(a);
  assign y = state;
endmodule
