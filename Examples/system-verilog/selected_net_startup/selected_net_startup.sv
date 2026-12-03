module selected_net_startup(input wire source);
  wire [1:0] bus;
  assign bus[0] = source;

  initial begin
    $display("BIT %b", bus[0]);
  end
endmodule
