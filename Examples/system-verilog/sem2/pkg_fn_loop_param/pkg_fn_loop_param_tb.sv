module pkg_fn_loop_param_tb;
  logic clk;
  logic [7:0] q;
  neutral_register dut(.clk(clk), .q(q));
  initial begin
    clk = 1'b0;
    #1 clk = 1'b1;
    #1;
    if (q !== 8'h00) $display("ROW q=%h", q);
    else $display("ROW q=00");
    $finish;
  end
endmodule
