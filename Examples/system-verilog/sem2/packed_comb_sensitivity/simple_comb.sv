module simple_comb #(parameter int N = 2) (input logic [N-1:0] a, output logic [N-1:0] y);
  logic [N-1:0] x, z;
  assign x = a;
  always_comb z = x;
  assign y = z;
endmodule
