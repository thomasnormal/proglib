module cast_u5 #(parameter int N=5) (input logic [7:0] x, output logic [N-1:0] y);
  assign y = N'(x);
endmodule
