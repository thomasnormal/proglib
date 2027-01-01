module simple_assign #(parameter int N = 2) (input logic [N-1:0] a, output logic [N-1:0] y);
  logic [N-1:0] x, z;
  assign x = a;
  assign z = x;
  assign y = z;
endmodule
