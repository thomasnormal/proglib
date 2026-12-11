module select_chain_array_member_dynamic_ctx (
    input  logic clk,
    input  logic [7:0] source,
    input  logic [1:0] idx,
    output logic [3:0] comb_out,
    output logic [3:0] ff_out
);
  typedef struct packed {
    logic [3:0] f;
    logic [3:0] g;
  } pair_t;
  pair_t [1:0] value;

  assign value[0].f = source[3:0];
  assign value[1].f = source[7:4];

  always_comb begin
    comb_out = value[idx].f;
  end

  always_ff @(posedge clk) begin
    ff_out <= value[idx].f;
  end
endmodule
