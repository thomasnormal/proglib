// Out-of-range element labels of parameter-based ranges (the envelope's ArraySel, raw
// labels): descending and ascending, element width 1 and 3, one label below and one past
// the range per target.  The writes have no effect (IEEE 1800-2023 11.5.1).
module pea_oor_param #(parameter int LO = 2)
                  (input logic [3:0] a, input logic [2:0] b,
                   output logic [LO+3:LO] p, output logic [LO:LO+3] q,
                   output logic [LO+1:LO][2:0] e, output logic [LO:LO+1][2:0] f);
  assign p[LO] = a[0];
  assign p[LO-1] = a[1];
  assign p[LO+4] = a[2];
  assign q[LO] = a[3];
  assign q[LO-1] = a[0];
  assign q[LO+4] = a[1];
  assign e[LO] = b;
  assign e[LO-1] = ~b;
  assign e[LO+2] = ~b;
  assign f[LO+1] = b;
  assign f[LO-1] = ~b;
  assign f[LO+2] = ~b;
endmodule
