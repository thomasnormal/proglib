// Only some elements assigned: the unassigned elements of a variable keep
// their initial value x (IEEE 1800-2023 6.8).
module pea_partial (input logic [2:0] d, output logic [2:0][2:0] o_v, output logic [1:0][3:0] o_w);
  assign o_v[1] = d;
  assign o_w[0] = {1'b0, d};
endmodule
