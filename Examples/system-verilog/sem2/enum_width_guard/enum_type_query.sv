module enum_type_query #(parameter int N = 2)
  (input logic [2:0] a, output logic [2:0] y);
  typedef enum logic [N-1:0] {ZERO = 0, ONE = 1} state_t;
  assign y = $bits(state_t);
endmodule
