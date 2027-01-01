module flat_slice #(parameter int N = 2) (input logic [N-1:0] a, output logic [N-1:0] y);
  logic [2*N-1:0] r;
  assign r[N-1:0] = a;
  always_comb r[2*N-1:N] = r[N-1:0];
  assign y = r[2*N-1:N];
endmodule
