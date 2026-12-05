module cast_u1 #(parameter int N=1) (input logic [7:0] x, output logic [N-1:0] y);
  assign y = N'(x);
endmodule
