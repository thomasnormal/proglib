module wor_fixture(input logic a, output logic y);
  wor w;
  assign w = a;
  assign y = w;
endmodule
