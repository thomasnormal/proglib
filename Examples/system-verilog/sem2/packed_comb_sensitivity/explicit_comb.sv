module explicit_comb #(parameter int N = 2) (input logic [N-1:0] a, output logic [N-1:0] y);
  logic [1:0][N-1:0] r;
  assign r[0] = a;
  always_comb r[1] = r[0];
  assign y = r[1];
endmodule
