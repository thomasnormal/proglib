module select_chain_array_member_nested_indexed_dynamic (
    input  logic [15:0] source,
    input  logic [1:0] idx,
    output logic [1:0] out
);
  typedef struct packed {
    logic [3:0] leaf;
    logic [3:0] spare;
  } inner_t;
  typedef struct packed {
    inner_t inner;
    logic [3:0] g;
  } outer_t;
  outer_t [1:0] value;

  assign value[0].inner.leaf = source[3:0];
  assign value[1].inner.leaf = source[7:4];
  assign out = value[idx].inner.leaf[1 +: 2];
endmodule
