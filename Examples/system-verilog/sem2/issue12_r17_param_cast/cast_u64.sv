module cast_u64 #(parameter int N=64) (input logic [7:0] x, output logic [N-1:0] y);
  assign y = N'(x);
endmodule
