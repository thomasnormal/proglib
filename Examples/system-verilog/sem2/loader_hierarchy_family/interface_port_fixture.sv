interface loader_bus;
  logic data;
endinterface

module interface_port_fixture(loader_bus bus, output logic y);
  assign y = bus.data;
endmodule
