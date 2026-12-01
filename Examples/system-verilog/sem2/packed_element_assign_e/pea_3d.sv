// Element selects of a three-dimensional packed array: each element of the
// first dimension is itself a [1:0][2:0] array, six bits wide.
module pea_3d (input logic [1:0][1:0][2:0] i_a, output logic [1:0][1:0][2:0] o_y);
  assign o_y[0] = i_a[1];
  assign o_y[1] = ~i_a[0];
endmodule
