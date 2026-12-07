module uwire_fixture(input logic a, output logic y);
  uwire w;
  assign w = a;
  assign y = w;
endmodule
