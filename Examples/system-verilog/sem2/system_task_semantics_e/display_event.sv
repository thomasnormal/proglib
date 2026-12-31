module tb;
  logic clk;
  logic fire;
  logic q;
  display_event dut(.clk(clk), .fire(fire), .q(q));
  initial begin
    clk = 0;
    fire = 0;
    #1 clk = 1;
    #1 clk = 0;
    fire = 1;
    #1 clk = 1;
    #1 $display("q=%b", q);
    #1 $finish;
  end
endmodule

module display_event(input logic clk, input logic fire, output logic q);
  always @(posedge clk) begin
    if (fire) $display("event-display");
    q <= fire;
  end
endmodule
