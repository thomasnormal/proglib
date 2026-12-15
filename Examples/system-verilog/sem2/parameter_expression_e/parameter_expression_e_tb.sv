module parameter_expression_e_tb;
  logic clk;
  logic d;
  logic [5:0] q;

  parameter_expression_e dut(.clk(clk), .d(d), .q(q));

  task automatic row(input integer index);
    $display("ROW %0d clk=%b d=%b q=%b", index, clk, d, q);
  endtask

  initial begin
    clk = 1'b0; d = 1'b0; #1; row(0);
    clk = 1'b1; #1; row(1);
    clk = 1'b0; d = 1'b1; #1; row(2);
    clk = 1'b1; #1; row(3);
    clk = 1'b0; d = 1'bx; #1; row(4);
    clk = 1'b1; #1; row(5);
    clk = 1'b0; d = 1'bz; #1; row(6);
    clk = 1'b1; #1; row(7);
    $finish;
  end
endmodule
