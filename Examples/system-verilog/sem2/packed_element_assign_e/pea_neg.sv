// A negative constant element label on a zero-based range: the write has no effect (IEEE 1800-2023 11.5.1).
module pea_neg (input logic [1:0][2:0] i_a, output logic [1:0][2:0] o_y);
  assign o_y[0] = i_a[0];
  assign o_y[-1] = i_a[1];
endmodule
