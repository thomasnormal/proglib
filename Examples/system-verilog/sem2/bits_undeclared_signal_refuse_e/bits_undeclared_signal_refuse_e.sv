module m(input logic [7:0] a, output logic [7:0] b);
  localparam int W = $bits(a);
  assign b = a;
endmodule
