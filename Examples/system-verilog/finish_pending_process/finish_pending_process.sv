module finish_pending_process;
  logic signal = 1'b0;

  always @(posedge signal) begin
    $display("EVENT");
  end

  initial begin
    #1 signal = 1'b1;
    $finish;
  end
endmodule
