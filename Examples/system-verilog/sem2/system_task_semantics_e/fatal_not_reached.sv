module fatal_not_reached(input logic clk, input logic fire, output logic q);
  always_ff @(posedge clk) begin
    if (!fire) $fatal(1, "must not fire");
    q <= fire;
  end
endmodule
module tb;
  logic clk=0, fire=1; logic q;
  fatal_not_reached dut(.clk(clk), .fire(fire), .q(q));
  always #1 clk = ~clk;
  initial begin
    $monitor("ROW t=%0t q=%b", $time, q);
    #5 $finish;
  end
endmodule
