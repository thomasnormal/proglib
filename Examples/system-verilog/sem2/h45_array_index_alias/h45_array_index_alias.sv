// Two always @* blocks write runtime-selected elements of one unpacked array.
module h45_array_index_alias(input logic i, j, a, b, output logic y0, y1);
  logic m [0:1];
  always @* m[i] = a;
  always @* m[j] = b;
  assign y0 = m[0];
  assign y1 = m[1];
endmodule
