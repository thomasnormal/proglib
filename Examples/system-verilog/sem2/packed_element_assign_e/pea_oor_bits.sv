// Out-of-range constant bit labels of a one-dimensional vector (element width 1),
// below and past the declared range: the writes have no effect (IEEE 1800-2023 11.5.1).
module pea_oor_bits (input logic [3:0] a, output logic [7:0] v);
  assign v[0] = a[0];
  assign v[-1] = a[1];
  assign v[8] = a[2];
  assign v[7] = a[3];
endmodule
