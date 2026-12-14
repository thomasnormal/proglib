module plain_always_profile_e_tb;
  logic clk = 1'b0;
  logic d = 1'b0;
  wire q;

  plain_always_profile_e dut(.clk(clk), .d(d), .q(q));

  initial begin
    #1 $display("ROW initial clk=%b d=%b q=%b", clk, d, q);
    d = 1'b1;
    clk = 1'b1;
    #1 $display("ROW known clk=%b d=%b q=%b", clk, d, q);
    clk = 1'b0;
    d = 1'bx;
    #1 $display("ROW hold_x clk=%b d=%b q=%b", clk, d, q);
    clk = 1'b1;
    #1 $display("ROW edge_x clk=%b d=%b q=%b", clk, d, q);
    clk = 1'b0;
    d = 1'bz;
    #1 $display("ROW hold_z clk=%b d=%b q=%b", clk, d, q);
    clk = 1'b1;
    #1 $display("ROW edge_z clk=%b d=%b q=%b", clk, d, q);
    $finish;
  end
endmodule
