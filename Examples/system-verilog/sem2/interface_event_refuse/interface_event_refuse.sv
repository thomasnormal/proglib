interface event_bus(input logic clk);
  logic value;
endinterface

module interface_event_refuse;
  logic clk;
  logic n;
  event_bus bus(clk);
  always @(posedge bus.clk) n = ~n;
endmodule
