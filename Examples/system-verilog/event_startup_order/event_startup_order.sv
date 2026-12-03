module event_startup_order;
  logic signal;

  always @(posedge signal) begin
    $display("EVENT");
  end

  initial begin
    signal = 1'b1;
  end
endmodule
