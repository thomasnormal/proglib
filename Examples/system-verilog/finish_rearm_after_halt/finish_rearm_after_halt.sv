// A finish at the same time as a ready clock process must terminate the slot.
module finish_rearm_after_halt;
  logic clk = 1'b0;
  int count = 0;

  always #5 clk = ~clk;
  always @(posedge clk) count++;

  initial begin
    #25;
    $display("done %0d", count);
    $finish;
  end
endmodule
