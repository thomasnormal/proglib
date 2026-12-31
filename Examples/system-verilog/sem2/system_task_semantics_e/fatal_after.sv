module fatal_after(input logic clk, input logic fire, output logic q);
  always_ff @(posedge clk) begin
    if (fire) begin
      $fatal(1, "stop %0d", fire);
      $display("AFTER");
      q <= 1'b1;
    end else q <= 1'b0;
  end
endmodule
module tb;
  logic clk=0, fire=0; logic q;
  fatal_after dut(.clk(clk), .fire(fire), .q(q));
  always #1 clk = ~clk;
  initial begin
    $monitor("ROW t=%0t q=%b", $time, q);
    #1 fire=1; #3 $finish;
  end
endmodule
