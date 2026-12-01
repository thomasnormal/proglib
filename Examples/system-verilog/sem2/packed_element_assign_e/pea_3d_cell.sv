// Two-index element selects of a three-dimensional packed array.
module pea_3d_cell (input logic [1:0][1:0][2:0] i_a, output logic [1:0][1:0][2:0] o_y);
  assign o_y[0][0] = i_a[1][1];
  assign o_y[0][1] = i_a[1][0];
  assign o_y[1][0] = i_a[0][1];
  assign o_y[1][1] = i_a[0][0];
endmodule
