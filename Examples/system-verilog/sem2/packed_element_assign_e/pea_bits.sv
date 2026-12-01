// Element width 1: bit-selects of one-dimensional vectors, descending,
// non-zero-based and ascending; only some bits are assigned.
module pea_bits (input logic [3:0] a,
                 output logic [7:0] v,
                 output logic [7:4] w,
                 output logic [0:3] u);
  assign v[0] = a[0];
  assign v[3] = a[1];
  assign v[7] = a[3];
  assign w[4] = a[0];
  assign w[7] = a[2];
  assign u[0] = a[3];
  assign u[2] = a[1];
endmodule
