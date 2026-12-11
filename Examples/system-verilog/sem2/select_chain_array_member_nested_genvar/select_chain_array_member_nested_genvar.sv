module select_chain_array_member_nested_genvar (
    input logic [3:0] source,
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

  for (genvar i = 0; i < 2; i++) begin : fill
    assign value[i].inner.leaf = source;
  end
  assign out = value[1].inner.leaf[3:2];
endmodule
