module wand_fixture(input logic a, output logic y);
  wand w;
  assign w = a;
  assign y = w;
endmodule
