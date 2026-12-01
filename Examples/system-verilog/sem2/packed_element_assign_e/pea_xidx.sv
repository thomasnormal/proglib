// An x index and a z index: the writes have no effect (IEEE 1800-2023 7.4.6, 11.5.1).
module pea_xidx (input logic [1:0][2:0] i_a, output logic [1:0][2:0] o_y, output logic [1:0][2:0] o_z);
  assign o_y[0] = i_a[0];
  assign o_y[1'bx] = i_a[1];
  assign o_z[1] = i_a[1];
  assign o_z[1'bz] = i_a[0];
endmodule
