module enum_struct_bound #(parameter int N = 2)
  (input logic [2:0] a, output logic [3:0] y);
  typedef enum logic [N-1:0] {ZERO = 0, ONE = 1} state_t;
  typedef struct packed {logic valid; state_t data;} entry_t;
  logic [$bits(entry_t)-1:0] q;
  assign q = {a[2], a};
  assign y = q;
endmodule
