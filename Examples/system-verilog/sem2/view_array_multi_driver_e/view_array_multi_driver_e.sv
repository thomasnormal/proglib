// A planted second driver checks that a net view is resolved or refused loudly.
module view_array_multi_driver_e(input logic clk, input logic [3:0] a, output logic [3:0] y);
  wire [3:0] view [0:1];
  assign view[0] = a;
  assign view[0] = 4'b0011;
  assign y = view[0];
endmodule
