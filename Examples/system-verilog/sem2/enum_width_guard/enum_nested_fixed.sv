module enum_nested_fixed #(parameter int N = 2)
  (input logic [2:0] a, output logic [2:0] p, u, output logic [3:0] y);
  typedef enum logic [1:0] {ZERO = 0, ONE = 1} state_t;
  typedef state_t [1:0] packed_pair_t;
  typedef state_t unpacked_pair_t [1:0];
  typedef struct packed {logic valid; state_t data;} entry_t;
  logic [$bits(entry_t)-1:0] q;
  localparam int LEN = $bits(unpacked_pair_t);
  assign q = {a[2], a};
  assign y = q;
  assign p = $bits(packed_pair_t);
  assign u = LEN;
endmodule
