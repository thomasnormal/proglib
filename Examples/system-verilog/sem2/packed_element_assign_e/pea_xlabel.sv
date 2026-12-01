// An x label of an element of a parameter-based [LO+1:LO] range (an ArraySel target): no effect (11.5.1).
module pea_xlabel #(parameter int LO = 3) (input logic [1:0][2:0] i_a, output logic [LO+1:LO][2:0] o_d);
  assign o_d[LO] = i_a[0];
  assign o_d[1'bx] = i_a[1];
endmodule
