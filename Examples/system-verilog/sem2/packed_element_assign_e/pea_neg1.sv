// A negative constant bit label of a one-dimensional vector (element width 1): no effect (11.5.1).
module pea_neg1 (input logic [3:0] a, output logic [7:0] v);
  assign v[0] = a[1];
  assign v[-1] = a[0];
endmodule
