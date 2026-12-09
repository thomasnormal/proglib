module port_int_width_child(input logic [63:0] p, output logic y);
  assign y = p[0];
endmodule

module port_int_width_fixture(output logic y);
  localparam longint L = 64'sd1 << 40;
  port_int_width_child child(.p(L));
  assign y = child.y;
endmodule
