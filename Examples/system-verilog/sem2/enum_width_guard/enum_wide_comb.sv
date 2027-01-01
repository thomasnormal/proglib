module enum_wide_comb #(parameter int W = 8)
  (input logic [7:0] a, output logic [7:0] y);
  typedef enum logic [W-1:0] {ZERO = 0, ONE = 1, TWO = 2} state_t;
  state_t state;
  always_comb state = state_t'(a);
  assign y = state;
endmodule
