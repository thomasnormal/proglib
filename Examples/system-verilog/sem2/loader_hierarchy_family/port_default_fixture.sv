module port_default_child(input logic p = 1'b1, output logic y);
  assign y = p;
endmodule

module port_default_fixture(output logic y);
  port_default_child child(.y(y));
endmodule
