// A continuous assignment to each element of a two-dimensional packed array
// (IEEE 1800-2023 7.4.5, 11.5.1, 10.3.2): every element assigned.
module pea_2d (input logic [1:0][2:0] i_a, output logic [1:0][2:0] o_y);
  assign o_y[0] = i_a[0];
  assign o_y[1] = i_a[1];
endmodule
