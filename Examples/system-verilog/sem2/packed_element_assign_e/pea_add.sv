// A context-determined right-hand side (IEEE 1800-2023 11.6.1, 11.8.2): the
// element width is the context width of the addition.
module pea_add (input logic [2:0] a, input logic [2:0] b,
                output logic [1:0][2:0] o_y, output logic [1:0][3:0] o_w);
  assign o_y[0] = a + b;
  assign o_y[1] = (a + b) >> 1;
  assign o_w[0] = a + b;
  assign o_w[1] = (a + b) >> 1;
endmodule
