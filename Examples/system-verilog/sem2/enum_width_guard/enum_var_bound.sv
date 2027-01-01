module enum_var_bound #(parameter int N = 2)
  (input logic [2:0] a, output logic [2:0] y);
  typedef enum logic [N-1:0] {ZERO = 0, ONE = 1} state_t;
  state_t state;
  logic [$bits(state)-1:0] q;
  assign q = a;
  assign y = q;
endmodule
