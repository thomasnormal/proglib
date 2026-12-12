module sva_identifier_select_refuse(input logic clk, input logic valid, input logic [1:0] data);
  property known_data;
    @(posedge clk) valid |-> !$isunknown(data);
  endproperty
  assert property (known_data);
endmodule
