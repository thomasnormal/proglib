// One element is deliberately left without a driver and must read z.
module view_array_undriven_e(input logic clk, input logic [3:0] a,
    output logic [3:0] y0, output logic [3:0] y1);
  wire [3:0] view [0:1];
  assign view[0] = a;
  assign y0 = view[0];
  assign y1 = view[1];
endmodule
