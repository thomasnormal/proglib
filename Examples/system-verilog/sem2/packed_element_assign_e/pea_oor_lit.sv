// Out-of-range literal labels of an ascending and of a non-zero-based range.
module pea_oor_lit (input logic [3:0] a, output logic [0:7] u, output logic [7:4] w);
  assign u[0] = a[0];
  assign u[8] = a[1];
  assign w[4] = a[2];
  assign w[3] = a[3];
endmodule
