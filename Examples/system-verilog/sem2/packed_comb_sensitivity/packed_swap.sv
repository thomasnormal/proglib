module packed_swap #(parameter int N = 2) (input logic [N-1:0] a, output logic [N-1:0] y);
  logic [1:0][N-1:0] r;
  assign r[1] = a;
  always_comb r[0] = r[1];
  assign y = r[0];
endmodule
