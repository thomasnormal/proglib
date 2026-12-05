module cast_s5 #(parameter int N=5) (input logic signed [7:0] x, output logic [N-1:0] y);
  assign y = N'(x);
endmodule
