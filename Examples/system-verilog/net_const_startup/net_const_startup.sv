module net_const_startup(input wire source);
  wire signal;
  assign signal = source;

  initial begin
    $display("SIGNAL %b", signal);
  end
endmodule
