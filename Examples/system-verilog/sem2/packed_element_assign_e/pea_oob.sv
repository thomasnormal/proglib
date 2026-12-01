// A constant index outside the declared range: the write has no effect
// (IEEE 1800-2023 7.4.6, 11.5.1).
module pea_oob (input logic [1:0][2:0] i_a, output logic [1:0][2:0] o_y);
  assign o_y[0] = i_a[0];
  assign o_y[2] = i_a[1];
endmodule
