module packed_block #(parameter int N = 2) (input logic [N-1:0] a, output logic [N-1:0] y);
  logic [1:0][N-1:0] r;
  always_comb begin r[0] = a; r[1] = r[0]; end
  assign y = r[1];
endmodule
