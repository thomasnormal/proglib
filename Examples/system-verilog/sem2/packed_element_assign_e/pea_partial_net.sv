// Only one element of a net driven: the undriven elements are z (IEEE 1800-2023 6.6).
module pea_partial_net (input logic [2:0] d, output wire [2:0][2:0] o_n);
  assign o_n[2] = ~d;
endmodule
