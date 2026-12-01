// Output ports of two instances connected to the elements of a packed array
// (IEEE 1800-2023 23.3.3: a port connection is a continuous assignment).
module pea_port_child (input logic [2:0] a, output logic [2:0] o);
  assign o = ~a;
endmodule

module pea_port (input logic [1:0][2:0] i_a, output logic [1:0][2:0] o_y);
  pea_port_child u0 (.a(i_a[0]), .o(o_y[0]));
  pea_port_child u1 (.a(i_a[1]), .o(o_y[1]));
endmodule
