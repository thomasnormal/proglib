module enum_packed_alias #(parameter int N = 2)
  (input logic [2:0] a, output logic [2:0] y);
  typedef enum logic [N-1:0] {ZERO = 0, ONE = 1} state_t;
  typedef state_t alias_t;
  typedef alias_t [1:0] pair_t;
  assign y = $bits(pair_t);
endmodule
