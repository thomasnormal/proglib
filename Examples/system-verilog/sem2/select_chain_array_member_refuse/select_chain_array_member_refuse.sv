module select_chain_array_member_refuse (
    input  logic [15:0] source,
    input  logic        idx,
    output logic [3:0]  out
);
  typedef struct packed {
    logic [3:0] f;
    logic [3:0] g;
  } pair_t;
  pair_t [1:0] value;

  assign value = source;
  assign out = value[idx].f;
endmodule
