module select_chain_array_member_dynamic_target_refuse (
    input logic clk,
    input logic [3:0] source,
    input logic [1:0] idx
);
  typedef struct packed {
    logic [3:0] f;
    logic [3:0] g;
  } pair_t;
  pair_t [1:0] blocking_value;
  pair_t [1:0] nba_value;

  always_comb begin
    blocking_value[idx].f = source;
  end

  always_ff @(posedge clk) begin
    nba_value[idx].f <= source;
  end
endmodule
