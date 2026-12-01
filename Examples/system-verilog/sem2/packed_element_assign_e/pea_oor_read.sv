// Reads through constant labels past the declared range give x (IEEE 1800-2023 11.5.1).
module pea_oor_read #(parameter int LO = 2)
                 (input logic [7:0] v, input logic [1:0][2:0] y, input logic [LO+3:LO] p,
                  output logic o1, output logic [2:0] o2, output logic o3, output logic [4:0] o4);
  assign o1 = v[8];
  assign o2 = y[2];
  assign o3 = p[LO+4];
  assign o4 = {v[8], y[2], p[LO+4]};
endmodule
