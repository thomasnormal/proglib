module delayed_assign_fixture(input logic a, output logic y);
  assign #1 y = a;
endmodule
