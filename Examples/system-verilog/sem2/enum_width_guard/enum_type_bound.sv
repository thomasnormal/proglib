module enum_type_bound #(parameter int N = 2)
  (input logic [2:0] a, output logic [2:0] y);
  typedef enum logic [N-1:0] {ZERO = 0, ONE = 1} state_t;
  logic [$bits(state_t)-1:0] q;
  assign q = a;
  assign y = q;
endmodule
