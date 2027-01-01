module enum_query_fixed #(parameter int N = 2)
  (input logic [2:0] a, output logic [2:0] y, z, t, v);
  typedef enum logic [1:0] {ZERO = 0, ONE = 1} state_t;
  state_t state;
  logic [$bits(state_t)-1:0] q;
  logic [$bits(state)-1:0] r;
  assign q = a;
  assign r = a;
  assign y = q;
  assign z = r;
  assign t = $bits(state_t);
  assign v = $bits(state);
endmodule
