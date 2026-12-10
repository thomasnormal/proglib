module select_chain_member_dynamic_refuse (
    input  logic [7:0] source,
    input  logic       idx,
    output logic [1:0] out
);
  typedef struct packed {
    logic [3:0] hi;
    logic [3:0] lo;
  } pair_t;
  pair_t value;

  assign value = source;
  assign out = value.hi[idx +: 2];
endmodule
