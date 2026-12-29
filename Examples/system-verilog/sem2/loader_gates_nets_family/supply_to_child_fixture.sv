module supply_to_child_cell(input wire VDD, input logic a, output logic y);
  assign y = a;
endmodule
module supply_to_child_fixture(input logic a, output logic y);
  supply1 VPWR;
  supply_to_child_cell u (.VDD(VPWR), .a(a), .y(y));
endmodule
