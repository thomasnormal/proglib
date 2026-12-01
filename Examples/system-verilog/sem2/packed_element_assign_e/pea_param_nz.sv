// A parameter sets the base of a non-zero-based dimension, descending and
// ascending; the element labels are parameter expressions.
module pea_param_nz #(parameter int LO = 3, parameter int W = 3)
                     (input logic [1:0][W-1:0] i_a,
                      output logic [LO+1:LO][W-1:0] o_d,
                      output logic [LO:LO+1][W-1:0] o_a);
  assign o_d[LO] = i_a[0];
  assign o_d[LO+1] = i_a[1];
  assign o_a[LO] = i_a[0];
  assign o_a[LO+1] = i_a[1];
endmodule
