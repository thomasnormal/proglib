// Constant select arithmetic uses the 32-bit signed int expression width.
module x6_sel #(parameter int P = 2147483647) (input logic [7:0] d, output logic e);
  assign e = d[((P + 1) >>> 30) + 4];
endmodule
