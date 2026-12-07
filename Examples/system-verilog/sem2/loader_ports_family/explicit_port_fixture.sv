module explicit_port_fixture (a, .q(y));
  input logic a;
  output logic y;
  assign y = a;
endmodule
