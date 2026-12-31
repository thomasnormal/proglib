module display_cond(input logic clk, input logic fire, output logic q);
  always_ff @(posedge clk) begin
    if (fire) begin
      $display("%m fire=%0d", fire);
      q <= 1'b1;
    end else q <= 1'b0;
  end
endmodule
module tb;
  logic clk=0, fire=0; logic q;
  display_cond dut(.clk(clk), .fire(fire), .q(q));
  always #1 clk = ~clk;
  initial begin
    $monitor("ROW t=%0t q=%b", $time, q);
    #1 fire=1; #2 fire=0; #2 $finish;
  end
endmodule
