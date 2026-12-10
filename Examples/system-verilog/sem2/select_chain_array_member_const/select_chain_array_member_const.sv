module select_chain_array_member_const (
    input  logic [7:0] source,
    output logic [1:0] out
);
  typedef struct packed {
    logic [3:0] f;
    logic [3:0] g;
  } pair_t;
  pair_t [1:0] value;

  assign value[0].f = source[3:0];
  assign out = value[0].f[3:2];
endmodule
