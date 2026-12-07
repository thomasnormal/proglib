module net_width_child(
  input logic [3:0] input_bus,
  output logic [1:0] output_bus
);
  assign output_bus = input_bus[1:0];
endmodule

module net_width_fixture(
  input wire [1:0] source_bus,
  output wire [3:0] result_bus
);
  net_width_child child(.input_bus(source_bus), .output_bus(result_bus));
endmodule
