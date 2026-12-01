// A read through a negative constant label gives x (IEEE 1800-2023 11.5.1).
module pea_oor_read_neg (input logic [7:0] v, output logic o1, output logic [1:0] o2);
  assign o1 = v[-1];
  assign o2 = {v[-1], v[0]};
endmodule
