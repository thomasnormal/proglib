module nested_memory_rank_param #(parameter int WIDTH = 4, parameter int LEVELS = 2, parameter int LANES = 2)
  (input logic [WIDTH-1:0] a, output logic [WIDTH-1:0] y);
  logic [WIDTH-1:0] tree [0:LEVELS-1][0:LANES-1];
  assign tree[0][0] = a;
  assign tree[0][1] = a ^ 4'h1;
  assign tree[1][0] = tree[0][0];
  assign tree[1][1] = tree[0][1];
  assign y = tree[1][0];
endmodule
