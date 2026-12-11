module select_chain_array_member_signed (
    input  logic [7:0] source,
    input  logic [1:0] idx,
    output logic [1:0] out
);
  typedef struct packed {
    logic signed [3:0] f;
    logic [3:0] g;
  } pair_t;
  pair_t [1:0] value;

  assign value[0].f = source[3:0];
  assign value[1].f = source[7:4];
  assign out = value[idx].f[3:2];
endmodule
