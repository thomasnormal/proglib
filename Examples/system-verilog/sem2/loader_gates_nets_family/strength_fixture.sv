module strength_fixture(input logic a, output logic y);
  wire (strong1, pull0) w;
  assign w = a;
  assign y = w;
endmodule
