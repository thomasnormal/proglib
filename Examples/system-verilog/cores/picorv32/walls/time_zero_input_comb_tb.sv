module time_zero_input_comb_tb;
  logic clk = 1'b0;
  logic d = 1'b0;
  logic q_input;
  logic q_no_input;

  time_zero_input_comb u_input (.clk(clk), .d(d), .q(q_input));
  time_zero_comb_no_input u_no_input (.clk(clk), .d(d), .q(q_no_input));

  always #5 clk = ~clk;

  initial begin
    #2 d = 1'b1;
    #8 $display("ROW first=%b second=%b", q_input, q_no_input);
    #1 $finish;
  end
endmodule
