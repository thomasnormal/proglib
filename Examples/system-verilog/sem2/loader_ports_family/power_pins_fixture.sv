// An undriven child inout contributes no reverse driver to the parent net.
module power_pins_cell(input logic a, output logic y,
                       inout wire VDD, inout wire VSS);
  assign y = a;
endmodule
module power_pins_fixture(input logic a, output logic y);
  wire vdd, vss;
  assign vdd = 1'b1;
  assign vss = 1'b0;
  power_pins_cell u (.a(a), .y(y), .VDD(vdd), .VSS(vss));
endmodule
