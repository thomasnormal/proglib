nettype logic user_wire;
module user_nettype_fixture(input logic a, output logic y);
  user_wire w;
  assign w = a;
  assign y = w;
endmodule
