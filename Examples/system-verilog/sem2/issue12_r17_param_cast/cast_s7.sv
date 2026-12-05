module cast_s7 #(parameter int N=7) (input logic signed [7:0] x, output logic [N-1:0] y);
  assign y = N'(x);
endmodule
