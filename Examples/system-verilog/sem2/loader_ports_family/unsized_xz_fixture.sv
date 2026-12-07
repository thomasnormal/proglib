module unsized_xz_child(input logic [7:0] input_bus, output logic [39:0] output_bus);
  assign output_bus = input_bus;
endmodule

module unsized_xz_fixture(output logic [39:0] result_bus);
  unsized_xz_child child(.input_bus('hx0), .output_bus(result_bus));
endmodule
