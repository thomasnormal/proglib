module select_chain_read_const (
    input  logic [7:0] source,
    output logic [1:0] out
);
  typedef struct packed {
    logic [3:0] hi;
    logic [3:0] lo;
  } pair_t;
  pair_t value;

  assign value = source;
  assign out = value.hi[3:2];
endmodule
